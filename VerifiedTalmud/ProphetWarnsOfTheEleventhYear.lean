import VerifiedTalmud.Catalog
/-! 28b:13–14. Years of Zedekiah’s reign: the prophet stands in the tenth year and warns about the eleventh, so the deed protects against a coming loss. The verse may give only good advice, not law. The first flag marks a verse that requires a deed, the second advice only. -/
namespace Talmud.ProphetWarnsOfTheEleventhYear
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יוסף", "קרא", "כתיב", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "וכתוב", "בספר", "וחתום", "שהרי", "נביא", "עומד", "בעשר", "ומזהיר", "על", "אחת", "עשרה"]
def paragraph14 : List String := ["א\"ל", "אביי", "דלמא", "התם", "עצה", "טובה", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14
abbrev warnsAhead (standing warnedAbout : Nat) : Nat := warnedAbout - standing
abbrev proofFromVerse (verseRequiresDeed goodAdviceOnly : Bool) := verseRequiresDeed && !goodAdviceOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "קרא"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["אביי", "דלמא", "התם"]) else
  false

theorem textualCase (s w : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 8 = ["שהרי", "נביא", "עומד", "בעשר", "ומזהיר", "על", "אחת", "עשרה"]) ∧
    (s = 10 → w = 11 → warnsAhead s w = 1) := by
  refine ⟨by decide, ?_⟩
  unfold warnsAhead
  omega

theorem consequence (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["דלמא", "התם", "עצה", "טובה"]) ∧
    (proofFromVerse true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ProphetWarnsOfTheEleventhYear
