import VerifiedTalmud.Catalog
/-! 49a:12–15. The flags mark Rabbis stringent about the wood, Rabbis lenient about leaven, and a case of idol worship. Stringent Rabbis cannot be the lenient side, and lenience about leaven does not carry over to idol worship. Rabbi Eliezer is Rabbi Eliezer ben Hyrcanus, as the mishna on the ashera shows. View 1 attributes the baraitot to Rabbi Eliezer and the Rabbis; view 2 to Rabbi Yose and the Rabbis. The Gemara settles on view 2. Rabbi Yose is Rabbi Yose ben Ḥalafta of the mishna. -/
namespace Talmud.WhichRabbisDisagreeWithRabbiEliezer
open Catalog

def paragraph12 : List String := ["רבנן", "דפליגי", "עליה", "דר\"א", "מאן", "נינהו"]
def paragraph13 : List String := ["אילימא", "רבנן", "דעצים", "אחמורי", "מחמרי"]
def paragraph14 : List String := ["אלא", "רבנן", "דשאור", "אימר", "דשמעת", "להו", "לרבנן", "דמקילי", "בשאור", "בעבודת", "כוכבים", "מי", "מקילי"]
def paragraph15 : List String := ["אלא", "לעולם", "הא", "רבי", "יוסי", "והא", "רבנן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev fitsRabbis (stringentWood lenientLeaven idolatry : Bool) : Bool := !stringentWood && lenientLeaven && !idolatry
abbrev resolution (view : Nat) : Bool := view = 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["דר\"א"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (l i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["אילימא", "רבנן", "דעצים", "אחמורי", "מחמרי"]) ∧
    (fitsRabbis true l i = false ∧ fitsRabbis false l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 7 = ["אלא", "לעולם", "הא", "רבי", "יוסי", "והא", "רבנן"]) ∧
    (resolution 2 = true ∧ resolution 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichRabbisDisagreeWithRabbiEliezer
