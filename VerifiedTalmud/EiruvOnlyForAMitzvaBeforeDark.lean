import VerifiedTalmud.Catalog
/-! 82a:10–11. The first flag says it serves a mitzva, the second that he accepted it while it was still day. One cannot establish an eiruv after dark. Rav Yosef reads the mishna’s house of mourning and wedding feast as a requirement: only for a mitzva, and only if accepted before dark. -/
namespace Talmud.EiruvOnlyForAMitzvaBeforeDark
open Catalog

def paragraph10 : List String := ["מתני׳", "כיצד", "משתתפין", "בתחומין", "מניח", "את", "החבית", "ואומר", "הרי", "זה", "לכל", "בני", "עירי", "לכל", "מי", "שילך", "לבית", "האבל", "או", "לבית", "המשתה", "וכל", "שקיבל", "עליו", "מבע\"י", "מותר", "משתחשך", "אסור", "שאין", "מערבין", "משתחשך:"]
def paragraph11 : List String := ["גמ׳", "אמר", "רב", "יוסף", "שאין", "מערבין", "אלא", "לדבר", "מצוה", "מאי", "קמ\"ל", "תנינא", "לכל", "מי", "שילך", "לבית", "האבל", "או", "לבית", "המשתה"]

def words : List String := paragraph10 ++ paragraph11
abbrev eiruvHolds (forMitzva acceptedBeforeDark : Bool) : Bool := forMitzva && acceptedBeforeDark

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 33).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 7 = ["וכל", "שקיבל", "עליו", "מבע\"י", "מותר", "משתחשך", "אסור"]) ∧
    (eiruvHolds true true = true ∧ eiruvHolds true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 35).take 5 = ["שאין", "מערבין", "אלא", "לדבר", "מצוה"]) ∧
    (eiruvHolds a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EiruvOnlyForAMitzvaBeforeDark
