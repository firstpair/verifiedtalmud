import VerifiedTalmud.Catalog
/-! 96b:6–7. Ninety-four myriads, a myriad being ten thousand: nine hundred forty thousand. The slain prophet is not identified with a catalog entry here (the catalog’s Zechariah is the son of Berechiah). The flags mark that he offered to kill them all and that he addressed the prophet by name. When he did both, the blood immediately rested. -/
namespace Talmud.NinetyFourMyriadsOverTheBoilingBlood
open Catalog

def paragraph6 : List String := ["אמרו", "ליה", "האי", "כהן", "ונביא", "הוא", "דאינבי", "להו", "לישראל", "בחורבנא", "דירושלם", "וקטלוהו", "אמר", "להו", "אנא", "מפייסנא", "ליה", "אייתי", "רבנן", "קטיל", "עילויה", "ולא", "נח", "אייתי", "דרדקי", "דבי", "רב", "קטיל", "עילויה", "ולא", "נח", "אייתי", "פרחי", "כהונה", "קטיל", "עילויה", "ולא", "נח", "עד", "די", "קטל", "עילויה", "תשעין", "וארבעה", "ריבוא", "ולא", "נח"]
def paragraph7 : List String := ["קרב", "לגביה", "אמר", "זכריה", "זכריה", "טובים", "שבהן", "איבדתים", "ניחא", "לך", "דאיקטלינהו", "לכולהו", "מיד", "נח", "הרהר", "תשובה", "בדעתיה", "אמר", "מה", "הם", "שלא", "איבדו", "אלא", "נפש", "אחת", "כך", "ההוא", "גברא", "מה", "תיהוי", "עליה", "ערק", "שדר", "פורטיתא", "לביתיה", "ואיתגייר"]

def words : List String := paragraph6 ++ paragraph7
abbrev killed (myriads : Nat) : Nat := myriads * 10000
abbrev restsWhen (offeredAll namedByHim : Bool) : Bool := offeredAll && namedByHim

theorem textualCase (m : Nat) :
    ((words.drop 38).take 9 = ["עד", "די", "קטל", "עילויה", "תשעין", "וארבעה", "ריבוא", "ולא", "נח"]) ∧
    (m = 94 → killed m = 940000) := by
  refine ⟨by decide, ?_⟩
  unfold killed
  omega

theorem consequence (o n : Bool) :
    ((words.drop 50).take 11 = ["זכריה", "זכריה", "טובים", "שבהן", "איבדתים", "ניחא", "לך", "דאיקטלינהו", "לכולהו", "מיד", "נח"]) ∧
    (restsWhen o n = true ↔ o = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> decide

end Talmud.NinetyFourMyriadsOverTheBoilingBlood
