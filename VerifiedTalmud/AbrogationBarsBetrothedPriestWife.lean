import VerifiedTalmud.Catalog
/-! 57b:14–16. The flags mark a woman who is only betrothed and a possible abrogation of the betrothal through a blemish found later. Both together keep her from eating. The flags mark a slave and a bride whom the husband had examined through his relatives before the canopy. Neither leaves room for abrogation; only an unexamined free woman does. -/
namespace Talmud.AbrogationBarsBetrothedPriestWife
open Catalog

def paragraph14 : List String := ["רב", "שמואל", "בר", "רב", "יהודה", "אמר", "משום", "סימפון"]
def paragraph15 : List String := ["אי", "הכי", "נכנסה", "לחופה", "ולא", "נבעלה", "נמי", "התם", "מיבדק", "בדיק", "לה", "והדר", "מעייל"]
def paragraph16 : List String := ["אלא", "מעתה", "עבד", "כהן", "שלקחו", "מישראל", "לא", "ליכול", "בתרומה", "משום", "סימפון", "סימפון", "בעבדים", "ליכא", "דאי", "דאבראי", "הא", "קחזי", "ליה", "ואי", "דגואי", "למלאכה", "קא", "בעי", "ושבסתר", "לא", "איכפת", "ליה", "נמצא", "גנב", "או"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev barredFromTeruma (onlyBetrothed abrogationPossible : Bool) := onlyBetrothed && abrogationPossible
abbrev abrogationRisk (isSlave examinedFirst : Bool) := !isSlave && !examinedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 0).take 5 = ["רב", "שמואל", "בר", "רב", "יהודה"]) else
  false

theorem textualCase (b a : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 0).take 8 = ["רב", "שמואל", "בר", "רב", "יהודה", "אמר", "משום", "סימפון"]) ∧
    (barredFromTeruma b a = true ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 32).take 3 = ["סימפון", "בעבדים", "ליכא"]) ∧
    (abrogationRisk true e = false ∧ (abrogationRisk false e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AbrogationBarsBetrothedPriestWife
