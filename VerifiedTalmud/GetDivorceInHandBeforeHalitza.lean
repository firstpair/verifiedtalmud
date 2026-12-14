import VerifiedTalmud.Catalog
/-! 112a:2–3. The flags mark her bill of divorce already in her hand and her claim that he never consummated. Rav sets the mishna where he has already divorced her, so only ḥalitza remains. The flags mark a claim made within thirty days and her denial of intercourse. Within thirty days the court forces ḥalitza; afterwards it only asks him. -/
namespace Talmud.GetDivorceInHandBeforeHalitza
open Catalog

def paragraph2 : List String := ["עד", "שכופין", "אותו", "לחלוץ", "ניכפנו", "לייבם", "אמר", "רב", "בשגיטה", "יוצא", "מתחת", "ידה"]
def paragraph3 : List String := ["מיתיבי", "יבמה", "שאמרה", "בתוך", "שלשים", "יום", "לא", "נבעלתי", "בין", "שהוא", "אומר", "בעלתי", "בין", "שהוא", "אומר", "לא", "בעלתי", "כופין", "אותו", "שיחלוץ", "לה", "לאחר", "שלשים", "יום", "מבקשין", "הימנו", "שיחלוץ", "לה"]

def words : List String := paragraph2 ++ paragraph3
abbrev forcedHalitza (divorceInHand denies : Bool) := divorceInHand && denies
abbrev forced (within30 deniesIntercourse : Bool) := within30 && deniesIntercourse

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["בשגיטה", "יוצא", "מתחת", "ידה"]) ∧
    (forcedHalitza true true = true ∧ forcedHalitza false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 33).take 7 = ["לאחר", "שלשים", "יום", "מבקשין", "הימנו", "שיחלוץ", "לה"]) ∧
    (forced true true = true ∧ forced false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GetDivorceInHandBeforeHalitza
