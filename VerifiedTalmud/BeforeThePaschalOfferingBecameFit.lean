import VerifiedTalmud.Catalog
/-! 9:6:4. With eligibility beginning on the fourteenth in this day-level comparison, death on the thirteenth precedes the cutoff and death on the fourteenth does not. If the thirteenth qualifies and the fourteenth fails solely by this timing rule, the cutoff on the day scale is forced to be the fourteenth. -/
namespace Talmud.BeforeThePaschalOfferingBecameFit
open Catalog

def words : List String := ["רִבִּי", "הִילָא", "בְשֵׁם", "שְׁמוּאֵל.", "מֵתוּ", "בְעָלִים", "בִּשְׁלֹשָׁה", "עָשָׂר.", "גּוּפוֹ", "קָרֵב", "שְׁלָמִים.", "וְלָמָּה", "לֹא", "אָמַר.", "בְּאַרְבָּעָה", "עָשָׂר.", "כָּל", "שֶׁנִּרְאֶה", "לִיקָּרֵב", "בְּפֶסַח", "אֵין", "גּוּפוֹ", "קָרֵב", "שְׁלָמִים."]

def useAsPeace (death firstFit : Nat) := death < firstFit

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 0).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 4).take 7 = ["מֵתוּ", "בְעָלִים", "בִּשְׁלֹשָׁה", "עָשָׂר.", "גּוּפוֹ", "קָרֵב", "שְׁלָמִים."] ∧
     (words.drop 16).take 8 = ["כָּל", "שֶׁנִּרְאֶה", "לִיקָּרֵב", "בְּפֶסַח", "אֵין", "גּוּפוֹ", "קָרֵב", "שְׁלָמִים."]) ∧
    (f = 14 → useAsPeace 13 f ∧ ¬ useAsPeace 14 f) := by
  refine ⟨by decide, ?_⟩
  unfold useAsPeace
  omega

theorem consequence (f : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 11).take 5 = ["וְלָמָּה", "לֹא", "אָמַר.", "בְּאַרְבָּעָה", "עָשָׂר."] ∧
     (words.drop 16).take 8 = ["כָּל", "שֶׁנִּרְאֶה", "לִיקָּרֵב", "בְּפֶסַח", "אֵין", "גּוּפוֹ", "קָרֵב", "שְׁלָמִים."]) ∧
    (useAsPeace 13 f → ¬ useAsPeace 14 f → f = 14) := by
  refine ⟨by decide, ?_⟩
  unfold useAsPeace
  omega

end Talmud.BeforeThePaschalOfferingBecameFit
