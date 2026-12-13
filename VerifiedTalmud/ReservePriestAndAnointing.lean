import VerifiedTalmud.Catalog
/-! 1:1:21. Preparing an alternate can leave two priests available while exactly one is anointed. Rabbi Yoḥanan cites rivalry. With the rule of a single anointing, adding a reserve increases the number left unanointed by one. -/
namespace Talmud.ReservePriestAndAnointing
open Catalog

def words : List String := ["מַתְקִינִין", "לֹו", "כֹהֵן", "אַחֵר", "תַּחְתָּיו", "שֶׁמָּא", "יֶאֱרַע", "בּוֹ", "פְסוּל.", "מַה.", "מְיַיחֲדִין", "לֵיהּ", "עִימֵּיהּ.", "אָמַר", "רִבִּי", "חַגַּיי.", "מֹשֶׁה.", "דְּאִין", "מְיַיחֲדִין", "לֵיהּ", "עִימֵּיהּ", "דּוּ", "קְטַל", "לֵיהּ.", "אוֹתוֹ.", "אֶחָד", "מוֹשְׁחִין", "וְאֵין", "מוֹשְׁחִין", "שְׁנַיִם.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מִפְּנֵי", "אֵיבָה."]

def admissible (appointed anointed : Nat) := anointed = 1 ∧ anointed ≤ appointed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-haggai» then decide ((words.drop 14).take 2 = ["רִבִּי", "חַגַּיי."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 0).take 5 = ["מַתְקִינִין", "לֹו", "כֹהֵן", "אַחֵר", "תַּחְתָּיו"] ∧
     (words.drop 25).take 5 = ["אֶחָד", "מוֹשְׁחִין", "וְאֵין", "מוֹשְׁחִין", "שְׁנַיִם."]) ∧
    (admissible 2 n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold admissible
  omega

theorem consequence (a n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 33).take 2 = ["מִפְּנֵי", "אֵיבָה."]) ∧
    (admissible a n → a + 1 - n = a - n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold admissible
  omega

end Talmud.ReservePriestAndAnointing
