import VerifiedTalmud.Catalog
/-! 47a:10–11. The first describes suspension and the second speech. The person key identifies the king associated with the calf. The English supplies Gehazi as the actor. The third concerns students kept from Elisha. The later complaint of crowding is read as evidence that attendance had previously been restricted. -/
namespace Talmud.ThreeAccountsOfGehazisConduct
open Catalog

def paragraph10 : List String := ["מאי", "עבד", "איכא", "דאמרי", "אבן", "שואבת", "תלה", "לו", "לחטאת", "ירבעם", "והעמידו", "בין", "שמים", "לארץ", "ואיכא", "דאמרי", "שם", "חקק", "לה", "אפומה", "והיתה", "אומרת", "אנכי", "ולא", "יהיה", "לך"]
def paragraph11 : List String := ["ואיכא", "דאמרי", "רבנן", "דחה", "מקמיה", "דכתיב", "(מלכים", "ב", "ו,", "א)", "ויאמרו", "בני", "הנביאים", "אל", "אלישע", "הנה", "נא", "המקום", "אשר", "אנחנו", "יושבים", "שם", "לפניך", "צר", "ממנו", "מכלל", "דעד", "האידנא", "לא", "הוה", "דחיק"]

def words : List String := paragraph10 ++ paragraph11
abbrev accounts : List (Person × String) := [(«yerovam-(son-of-nebat)»,"suspension"),(«yerovam-(son-of-nebat)»,"speech"),(«elisha»,"exclusion")]

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 9).take 1 = ["ירבעם"]) else
  if p = «elisha» then decide ((words.drop 40).take 1 = ["אלישע"]) else
  false

theorem textualCase  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 4).take 6 = ["אבן", "שואבת", "תלה", "לו", "לחטאת", "ירבעם"] ∧
     (words.drop 16).take 4 = ["שם", "חקק", "לה", "אפומה"]) ∧
    ((accounts.take 2).map Prod.fst = [«yerovam-(son-of-nebat)»,«yerovam-(son-of-nebat)»] ∧ (accounts.take 2).map Prod.snd = ["suspension","speech"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 28).take 3 = ["רבנן", "דחה", "מקמיה"] ∧
     (words.drop 36).take 5 = ["ויאמרו", "בני", "הנביאים", "אל", "אלישע"]) ∧
    (accounts.drop 2 = [(«elisha»,"exclusion")] ∧ accounts.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeAccountsOfGehazisConduct
