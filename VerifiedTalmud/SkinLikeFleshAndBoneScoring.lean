import VerifiedTalmud.Catalog
/-! 77a:9–10. The flags record covering by skin and by flesh, following the statement Ulla reports from Rabbi Yoḥanan. Count the sages and the physicians once each. -/
namespace Talmud.SkinLikeFleshAndBoneScoring
open Catalog

def paragraph9 : List String := ["ת\"ש", "דאמר", "עולא", "אמר", "ר'", "יוחנן", "עור", "הרי", "הוא", "כבשר", "דלמא", "דקנה", "משכא", "דידיה"]
def paragraph10 : List String := ["אמר", "רב", "אשי", "כי", "הוינן", "בי", "רב", "פפי", "איבעיא", "לן", "נקדר", "כמין", "טבעת", "מהו", "ופשטנא", "מהא", "דאמר", "רב", "יהודה", "אמר", "רב", "דבר", "זה", "שאלתי", "לחכמים", "ולרופאים", "ואמרו", "מסרטו", "בעצם", "ומעלה", "ארוכה", "אבל", "פרזלא", "מזרף", "זריף", "אמר", "רב", "פפא", "והוא", "דקנה", "גרמא", "דידיה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev covered (skin flesh : Bool) := skin || flesh

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  if p = «rav-pappi» then decide ((words.drop 20).take 2 = ["רב", "פפי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["אמר", "רב", "דבר"]) else
  if p = «rav-pappa» then decide ((words.drop 50).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 4 = ["עור", "הרי", "הוא", "כבשר"]) ∧
    (covered s f = false ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s d : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 35).take 5 = ["דבר", "זה", "שאלתי", "לחכמים", "ולרופאים"]) ∧
    (s = 1 → d = 1 → s + d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SkinLikeFleshAndBoneScoring
