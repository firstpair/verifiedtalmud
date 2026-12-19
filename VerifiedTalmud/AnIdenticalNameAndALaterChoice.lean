import VerifiedTalmud.Catalog
/-! 3a:3–6. Assume the proposed recipient is the younger wife. The document for the elder cannot be transferred, regardless of rules about deferred or absent specification. Deny retroactive determination. Two candidate rules still fit both rejections while disagreeing on an unspecified document. -/
namespace Talmud.AnIdenticalNameAndALaterChoice
open Catalog

def paragraph3 : List String := ["אלא", "מהא", "יתר", "על", "כן", "יש", "לו", "שתי", "נשים", "ששמותיהן", "שוות", "כתב", "לגרש", "את", "הגדולה", "לא", "יגרש", "בו", "את", "הקטנה"]
def paragraph4 : List String := ["דילמא", "שאני", "התם", "דאינתיק", "ליה", "לשם", "גירושין", "דההיא"]
def paragraph5 : List String := ["אלא", "מהא", "יתר", "על", "כן", "אמר", "ללבלר", "כתוב", "ולאיזה", "שארצה", "אגרש", "פסול", "לגרש", "בו"]
def paragraph6 : List String := ["דילמא", "שאני", "התם", "דאין", "ברירה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
inductive Wording where
  | elder | younger | chooseLater | unspecified
  deriving DecidableEq
def forYounger (retro generic : Bool) : Wording → Bool
  | .elder => false
  | .younger => true
  | .chooseLater => retro
  | .unspecified => generic

theorem textualCase (retro ordinary : Bool) :
    ((words.drop 5).take 6 = ["יש", "לו", "שתי", "נשים", "ששמותיהן", "שוות"] ∧
     (words.drop 11).take 9 = ["כתב", "לגרש", "את", "הגדולה", "לא", "יגרש", "בו", "את", "הקטנה"] ∧
     (words.drop 23).take 5 = ["דאינתיק", "ליה", "לשם", "גירושין", "דההיא"]) ∧
    (forYounger retro ordinary .elder = false ∧ forYounger retro ordinary .younger = true) := by
  refine ⟨by decide, ?_⟩
  cases retro <;> cases ordinary <;> decide

theorem consequence (w : Wording) :
    ((words.drop 35).take 7 = ["כתוב", "ולאיזה", "שארצה", "אגרש", "פסול", "לגרש", "בו"] ∧
     (words.drop 42).take 5 = ["דילמא", "שאני", "התם", "דאין", "ברירה"]) ∧
    (forYounger false true w ≠ forYounger false false w ↔ w = .unspecified) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AnIdenticalNameAndALaterChoice
