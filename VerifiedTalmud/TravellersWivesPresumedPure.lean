import VerifiedTalmud.Catalog
/-! 12a:11–13. The first flag records that the husband left her in a state of purity; the second, that she has a fixed cycle, as the Gemara reads Shmuel’s view. When she has a fixed cycle and he requests intimacy, that counts as an examination; Rav Pappa then asks Rava whether one may act on it. -/
namespace Talmud.TravellersWivesPresumedPure
open Catalog

def paragraph11 : List String := ["ת\"ר", "חמרין", "ופועלין", "והבאין", "מבית", "האבל", "ומבית", "המשתה", "נשיהם", "להם", "בחזקת", "טהרה", "ובאין", "ושוהין", "עמהם", "בין", "ישנות", "בין", "ערות", "בד\"א", "שהניחן", "בחזקת", "טהרה", "אבל", "הניחן", "בחזקת", "טומאה", "לעולם", "היא", "טמאה", "עד", "שתאמר", "לו", "טהורה", "אני"]
def paragraph12 : List String := ["והא", "שמואל", "במאי", "מוקי", "לה", "אי", "בשיש", "לה", "וסת", "קשיא", "ערה", "ואי", "בשאין", "לה", "וסת", "קשיא", "בין", "ערה", "בין", "ישנה"]
def paragraph13 : List String := ["לעולם", "בשיש", "לה", "וסת", "וכיון", "שתבעה", "אין", "לך", "בדיקה", "גדולה", "מזו", "אמר", "ליה", "רב", "פפא", "לרבא", "מהו", "למעבד", "כי", "הא", "מתניתא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev presumedPure (leftPure hasFixedCycle : Bool) : Bool := leftPure && hasFixedCycle

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 36).take 1 = ["שמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 69).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 70).take 1 = ["לרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["נשיהם", "להם", "בחזקת", "טהרה"]) ∧
    (presumedPure l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 55).take 4 = ["לעולם", "בשיש", "לה", "וסת"]) ∧
    (presumedPure true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TravellersWivesPresumedPure
