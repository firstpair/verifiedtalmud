import VerifiedTalmud.Catalog
/-! 4b:9–11. The first flag marks Rabbi’s view and the second that a private domain lies between the two public domains. Rabbi appears only as an abbreviation and is not linked. One for carrying out and one for carrying in, as Rav Yehuda reports in the name of Shmuel. -/
namespace Talmud.ThrowingAcrossAPrivateDomain
open Catalog

def paragraph9 : List String := ["אלא", "הא", "ר'", "דתניא", "זרק", "מרה\"ר", "לרה\"ר", "ורה\"י", "באמצע", "ר'", "מחייב", "וחכמים", "פוטרין"]
def paragraph10 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "מחייב", "היה", "ר'", "שתים", "אחת", "משום", "הוצאה", "ואחת", "משו'", "הכנסה", "אלמא", "לא", "בעי", "עקירה", "ולא", "הנחה", "ע\"ג", "מקום", "ד'", "על", "ד'"]
def paragraph11 : List String := ["הא", "איתמר", "עלה", "רב", "ושמואל", "דאמרי", "תרווייהו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev liable (rebbiView privateBetween : Bool) := rebbiView && privateBetween
abbrev offerings (carryOut bringIn : Nat) : Nat := carryOut + bringIn

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 42).take 2 = ["רב", "ושמואל"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["מחייב", "וחכמים", "פוטרין"]) ∧
    (liable r p = true ↔ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (o i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 7 = ["שתים", "אחת", "משום", "הוצאה", "ואחת", "משו'", "הכנסה"]) ∧
    (o = 1 → i = 1 → offerings o i = 2) := by
  refine ⟨by decide, ?_⟩
  unfold offerings
  omega

end Talmud.ThrowingAcrossAPrivateDomain
