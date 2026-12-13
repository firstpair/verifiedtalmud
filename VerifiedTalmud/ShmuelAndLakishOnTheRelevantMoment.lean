import VerifiedTalmud.Catalog
/-! 1:1:12. Index the reported mental state by time. A rule using the moment of the act allows two histories to agree through an earlier time yet differ at the later one. If the state remains lucid between recovery and the act, the criterion carries over. This does not assume that recovery by itself guarantees persistence. -/
namespace Talmud.ShmuelAndLakishOnTheRelevantMoment
open Catalog

def words : List String := ["פְּעָמִים", "שׁוֹטֶה", "[פְעָמִים", "חָלוּם", "הֲרֵי", "הוּא", "כְפִיקֵּחַ", "לְכָל", "דָּבָר]", "בְּשָׁעָה", "שֶׁהוּא", "שׁוֹטֶה", "הֲרֵי", "הוּא", "כְשׁוֹטֶה", "לְכָל", "דְּבָרָיו.", "וּבְשָׁעָה", "שֶׁהוּא", "חָלוּם", "הֲרֵי", "הוּא", "כְפִיקֵּחַ", "לְכָל", "דָּבָר.", "אָתָא", "עוּבְדָא", "קוֹמֵי", "שְׁמוּאֵל", "אָמַר", "כַּד", "דּוּ", "חָלוּם", "יִתֵּן", "גֶּט.", "וְיִשְׁאוֹל", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לִכְשֶׁיִּשְׁתַּפֶּה", "דּוּ", "בָּהּ", "דִּשְׁמוּאֵל.", "מִן", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דְּהוּא", "אָמַר", "כַּד", "דּוּ", "חֲלוּם", "יִתֵּן", "גֶּט", "וְתַחֲלִימֵנִי", "וְהַחֲיֵינִי."]

def qualified (history : Nat → Bool) (t : Nat) := history t = true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 41).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 3 = ["בְּשָׁעָה", "שֶׁהוּא", "שׁוֹטֶה"] ∧
     (words.drop 17).take 3 = ["וּבְשָׁעָה", "שֶׁהוּא", "חָלוּם"] ∧
     (words.drop 30).take 5 = ["כַּד", "דּוּ", "חָלוּם", "יִתֵּן", "גֶּט."]) ∧
    (a < b → ∃ f g : Nat → Bool, (∀ t, t ≤ a → f t = g t) ∧ qualified f b ∧ ¬ qualified g b) := by
  refine ⟨by decide, ?_⟩
  intro h; refine ⟨fun _ => true, fun t => decide (t < b), ?_, rfl, ?_⟩
  · intro t ht; simp; omega
  · simp [qualified]

theorem consequence (f : Nat → Bool) (r a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 45).take 4 = ["לִכְשֶׁיִּשְׁתַּפֶּה", "דּוּ", "בָּהּ", "דִּשְׁמוּאֵל."] ∧
     (words.drop 56).take 5 = ["כַּד", "דּוּ", "חֲלוּם", "יִתֵּן", "גֶּט"] ∧
     (words.drop 41).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) ∧
    (qualified f r → (∀ t, r ≤ t → t ≤ a → f t = f r) → r ≤ a → qualified f a) := by
  refine ⟨by decide, ?_⟩
  intro h stable hr; exact (stable a hr (Nat.le_refl a)).trans h

end Talmud.ShmuelAndLakishOnTheRelevantMoment
