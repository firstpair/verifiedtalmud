import VerifiedTalmud.Catalog
/-! 4a:21–22, 4a:23–24, 4a:25, 4a:26–27. Distinguish the proposed use for additional offerings from Rav Pinḥas son of Rav Ami’s use for the intended owner. In the reply a second textual feature can support both. Mark slaughter as the act singled out by the participants’ intention in the paschal case. Without a further bridge each other service is outside this narrow test. Take the designation condition as common to all four acts for kind. Under the proposed transfer, owner designation likewise cannot vary by act. This is the proposal before objections. Use the four-service and communal distinctions as the two retained grounds. Count separately the disputed distinctions about intrinsic defect and death. -/
namespace Talmud.OwnerAndOfferingInFourServices
open Catalog

def paragraph21 : List String := ["ואכתי", "מיבעי", "ליה", "חטאת", "ואשם", "מנין", "תלמוד", "לומר", "זבח"]
def paragraph22 : List String := ["אם", "כן", "נכתוב", "קרא", "ובשר", "תודת", "שלמיו", "[זבח]", "מאי", "זבח", "שמע", "מינה", "תרתי"]
def paragraph23 : List String := ["אשכחן", "זביחה", "שאר", "עבודות", "מנלן"]
def paragraph24 : List String := ["וכי", "תימא", "לילף", "מזביחה", "מה", "לזביחה", "שכן", "פוסל", "שלא", "לשם", "אוכלין", "בפסח"]
def paragraph25 : List String := ["נאמרה", "זביחה", "בשינוי", "קודש", "ונאמרה", "זביחה", "בשינוי", "בעלים", "מה", "זביחה", "האמורה", "בשינוי", "קודש", "לא", "חלקת", "בין", "זביחה", "לשאר", "עבודות", "אף", "זביחה", "האמורה", "בשינוי", "בעלים", "לא", "תחלק", "בהן", "בין", "זביחה", "לשאר", "עבודות"]
def paragraph26 : List String := ["איכא", "למיפרך", "מה", "לשינוי", "קודש", "שכן", "פסולה", "בגופה", "וישנו", "בארבע", "עבודות"]
def paragraph27 : List String := ["וישנו", "לאחר", "מיתה", "וישנו", "בציבור", "כביחיד"]
def context4ap18 : List String := ["אמר", "רב", "פנחס", "בריה", "דרב", "אמי", "אמר", "קרא", "(ויקרא", "ז,", "טו)", "ובשר", "זבח", "תודה", "שלמיו", "שתהא", "זביחה", "לשם", "תודה", "אם", "אינו", "ענין", "לשינוי", "קודש", "דנפקא", "לן", "מהתם", "תנהו", "ענין", "לשינוי", "בעלים"]
def context4bp1 : List String := ["ואע\"ג", "דתרתי", "לאו", "דוקא", "תרתי", "מיהא", "דוקא"]
def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27

inductive Act where
  | slaughter | receive | convey | apply
  deriving DecidableEq
def extended (other : Bool) (a : Act) := decide (a = .slaughter) || other
def objections (intrinsic afterDeath : Bool) : Nat :=
  2 + (if intrinsic then 1 else 0) + (if afterDeath then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas-b-rav-ami» then decide ((context4ap18.drop 1).take 5 = ["רב", "פנחס", "בריה", "דרב", "אמי"]) else
  false

theorem twoInferences (extra owner : Bool) :
    (inPassage «rav-pinehas-b-rav-ami» = true ∧
     (context4ap18.drop 27).take 4 = ["תנהו", "ענין", "לשינוי", "בעלים"] ∧
     (words.drop 3).take 3 = ["חטאת", "ואשם", "מנין"] ∧
     (words.drop 19).take 3 = ["שמע", "מינה", "תרתי"]) ∧
    ((extra || owner) ≠ (extra && owner) ↔ extra ≠ owner) := by
  refine ⟨by decide, ?_⟩
  cases extra <;> cases owner <;> decide

theorem unequalServices (a : Act) :
    ((words.drop 24).take 3 = ["שאר", "עבודות", "מנלן"] ∧
     (words.drop 33).take 6 = ["שכן", "פוסל", "שלא", "לשם", "אוכלין", "בפסח"]) ∧
    (extended false a ≠ extended true a ↔ a ≠ .slaughter) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem proposedBridge :
    (inPassage «rav-pinehas-b-rav-ami» = true ∧
     (words.drop 52).take 6 = ["לא", "חלקת", "בין", "זביחה", "לשאר", "עבודות"] ∧
     (words.drop 63).take 7 = ["לא", "תחלק", "בהן", "בין", "זביחה", "לשאר", "עבודות"]) ∧
    (∀ a b, extended true a = extended true b) := by
  refine ⟨by decide, ?_⟩
  intro a b
  simp [extended]

theorem fourChallenges (i d : Bool) :
    ((context4bp1.drop 4).take 3 = ["תרתי", "מיהא", "דוקא"] ∧
     (words.drop 76).take 5 = ["פסולה", "בגופה", "וישנו", "בארבע", "עבודות"] ∧
     (words.drop 81).take 6 = ["וישנו", "לאחר", "מיתה", "וישנו", "בציבור", "כביחיד"]) ∧
    ((objections i d = 2 ↔ i = false ∧ d = false) ∧ 2 ≤ objections i d ∧ objections i d ≤ 4) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

end Talmud.OwnerAndOfferingInFourServices
