import VerifiedTalmud.Catalog
/-! 17b:10. The proposed resolution separates disqualification from karet. Encode the two outcomes in that order and compare Rabbi Eliezer’s ruling with the Rabbis’ ruling. The first account allows the case to both. On the next side Rabbi Yehuda reports unanimous invalidity. Rabbi Elazar alone reports disagreement on this case, assigning disqualification to Rabbi Eliezer and validity to the Rabbis. -/
namespace Talmud.ThreeAccountsOfLeavingTheBlood
open Catalog

def words : List String := ["לא", "דכולי", "עלמא", "כרת", "ליכא", "והכא", "ג'", "מחלוקת", "בדבר", "ת\"ק", "סבר", "בהנך", "פליגי", "להניח", "דברי", "הכל", "כשר"]
def context17bp6 : List String := ["דתניא", "השוחט", "את", "הזבח", "לשתות", "מדמו", "למחר", "להקטיר", "מבשרו", "למחר", "לאכול", "מאימוריו", "למחר", "כשר", "ור\"א", "פוסל", "להניח", "מדמו", "למחר", "רבי", "יהודה", "פוסל", "אמר", "ר\"א", "אף", "בזו", "ר\"א", "פוסל", "וחכמים", "מכשירין"]
def context17bp8 : List String := ["אלא", "אליבא", "דר\"א", "ואמר", "ר'", "אלעזר", "אף", "בזו", "ר\"א", "פוסל", "וחכמים", "מכשירין", "ר'", "אלעזר", "היינו", "ר'", "יהודה"]
def context17bp9 : List String := ["אלא", "לאו", "כרת", "איכא", "בינייהו", "דר'", "יהודה", "(דת\"ק)", "סבר", "להניח", "פסולא", "בעלמא", "בהנך", "כרת", "נמי", "מיחייב", "ואתא", "ר'", "אלעזר", "למימר", "אידי", "ואידי", "פסול", "ואין", "בו", "כרת"]
def context18ap1 : List String := ["ור'", "יהודה", "סבר", "בהנך", "פליגי", "להניח", "דברי", "הכל", "פסול", "מאי", "טעמא", "גזירה", "מקצת", "דמו", "אטו", "כל", "דמו", "וכל", "דמו", "פסולא", "דאורייתא"]
def context18ap3 : List String := ["ואתא", "ר'", "אלעזר", "למימר", "אף", "בזו", "ר'", "אליעזר", "פוסל", "וחכמים", "מכשירין"]


inductive Report where
  | first | yehuda | elazar
  deriving DecidableEq
def rule (r : Report) (eliezer : Bool) : Bool × Bool :=
  (match r with
    | .first => false
    | .yehuda => true
    | .elazar => eliezer, false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context17bp6.drop 14).take 2 = ["ור\"א", "פוסל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context17bp6.drop 19).take 3 = ["רבי", "יהודה", "פוסל"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context17bp8.drop 5).take 3 = ["אלעזר", "אף", "בזו"]) else
  false

theorem sharedLimit (r : Report) (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context17bp9.drop 20).take 6 = ["אידי", "ואידי", "פסול", "ואין", "בו", "כרת"] ∧
     (words.drop 0).take 5 = ["לא", "דכולי", "עלמא", "כרת", "ליכא"] ∧
     (words.drop 5).take 4 = ["והכא", "ג'", "מחלוקת", "בדבר"]) ∧
    ((rule r e).2 = false ∧ rule .first e = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

theorem threeReports (r : Report) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context18ap1.drop 5).take 4 = ["להניח", "דברי", "הכל", "פסול"] ∧
     (context18ap3.drop 7).take 4 = ["אליעזר", "פוסל", "וחכמים", "מכשירין"] ∧
     (words.drop 9).take 8 = ["ת\"ק", "סבר", "בהנך", "פליגי", "להניח", "דברי", "הכל", "כשר"]) ∧
    ((rule r true ≠ rule r false ↔ r = .elazar) ∧ (rule r true = (false,false) ↔ r = .first)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThreeAccountsOfLeavingTheBlood
