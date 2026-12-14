import VerifiedTalmud.Catalog
/-! 52b:31–33. The flags mark a party of gentiles and spices used for idolatry. An unspecified party of gentiles is taken to be devoted to idolatry, so its spices get no blessing. The mishna states its reason: one does not bless over the spices of idolatry, and that is why one does not bless over the spices of gentiles. Spices from neither source may be blessed. -/
namespace Talmud.GentilePartySpices
open Catalog

def paragraph31 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הכא", "במסבת", "עובדי", "כוכבים", "עסקינן", "מפני", "שסתם", "מסבת", "עובדי", "כוכבים", "לע\"ז", "היא"]
def paragraph32 : List String := ["הא", "מדקתני", "סיפא", "אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "ע\"ז", "מכלל", "דרישא", "לאו", "בע\"ז", "עסקינן"]
def paragraph33 : List String := ["א\"ר", "חנינא", "מסורא", "מה", "טעם", "קאמר", "מה", "טעם", "אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "עכו\"ם", "מפני", "שסתם", "מסבת", "עובדי", "כוכבים", "לע\"ז"]

def words : List String := paragraph31 ++ paragraph32 ++ paragraph33
abbrev mayBless (gentileParty forIdolatry : Bool) := !(gentileParty || forIdolatry)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הכא"]) else
  if p = «rav-hanina-from-sura» then decide ((words.drop 36).take 2 = ["חנינא", "מסורא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 5).take 5 = ["הכא", "במסבת", "עובדי", "כוכבים", "עסקינן"]) ∧
    (mayBless true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 38).take 3 = ["מה", "טעם", "קאמר"]) ∧
    (mayBless g true = false ∧ mayBless false false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GentilePartySpices
