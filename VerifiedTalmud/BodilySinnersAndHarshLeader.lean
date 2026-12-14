import VerifiedTalmud.Catalog
/-! 17a:10–11. The first flag selects the group. Rav names a different mark for each group. The flags record excessive fear cast on the community and a purpose for the sake of Heaven. Both conditions of the saying are required. -/
namespace Talmud.BodilySinnersAndHarshLeader
open Catalog

def paragraph10 : List String := ["פושעי", "ישראל", "בגופן", "מאי", "ניהו", "אמר", "רב", "קרקפתא", "דלא", "מנח", "תפלין", "פושעי", "אומות", "העולם", "בגופן", "אמר", "רב", "בעבירה"]
def paragraph11 : List String := ["ושנתנו", "חיתיתם", "בארץ", "חיים", "אמר", "רב", "חסדא", "זה", "פרנס", "המטיל", "אימה", "יתירה", "על", "הצבור", "שלא", "לשם", "שמים", "א\"ר", "יהודה", "אמר", "רב", "כל", "פרנס", "המטיל", "אימה", "יתירה", "על", "הצבור", "שלא", "לשם", "שמים", "אינו", "רואה", "בן", "תלמיד", "חכם", "שנאמר", "(איוב", "לז,", "כד)", "לכן", "יראוהו", "אנשים", "לא", "יראה", "כל", "חכמי", "לב"]

def words : List String := paragraph10 ++ paragraph11
abbrev bodily (israel noTefillin transgression : Bool) := if israel then noTefillin else transgression
abbrev condemned (excessiveFear forHeaven : Bool) := excessiveFear && !forHeaven

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "קרקפתא"]) else
  if p = «rav-chisda» then decide ((words.drop 24).take 1 = ["חסדא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 7).take 4 = ["קרקפתא", "דלא", "מנח", "תפלין"]) ∧
    (bodily true t s = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (e h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 25).take 10 = ["זה", "פרנס", "המטיל", "אימה", "יתירה", "על", "הצבור", "שלא", "לשם", "שמים"]) ∧
    (condemned e h = true ↔ e = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.BodilySinnersAndHarshLeader
