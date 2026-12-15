import VerifiedTalmud.Catalog
/-! 5a:14–15. The first flag marks that the wife is an expert, the second that he is certain of it. Rava was certain that Rav Ḥisda’s daughter was expert, so he could rely on her. The first flag marks a master who brings evils and troubles on his slave, the second that he still sustains him. A slave whose master brings troubles on him—what hope has he? The definition gives hope only where the master still sustains him. -/
namespace Talmud.RavasWifeTheDaughterOfRavChisda
open Catalog

def paragraph14 : List String := ["והא", "רבא", "משגר", "שאני", "בת", "רב", "חסדא", "דקים", "ליה", "בגווה", "דבקיאה"]
def paragraph15 : List String := ["רבי", "יוחנן", "כי", "מטי", "להאי", "קרא", "בכי", "(דברים", "לא,", "כא)", "והיה", "כי", "תמצאן", "אותו", "רעות", "רבות", "וצרות", "עבד", "שרבו", "ממציא", "לו", "רעות", "וצרות", "תקנה", "יש", "לו"]

def words : List String := paragraph14 ++ paragraph15
abbrev maySend (expertWife certain : Bool) : Bool := expertWife && certain
abbrev hopeForSlave (masterBringsTroubles : Bool) (feedsHim : Bool) : Bool := !masterBringsTroubles || feedsHim

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["דקים", "ליה", "בגווה", "דבקיאה"]) ∧
    (maySend e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 9 = ["עבד", "שרבו", "ממציא", "לו", "רעות", "וצרות", "תקנה", "יש", "לו"]) ∧
    (hopeForSlave true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavasWifeTheDaughterOfRavChisda
