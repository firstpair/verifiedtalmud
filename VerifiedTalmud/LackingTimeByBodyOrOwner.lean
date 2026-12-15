import VerifiedTalmud.Catalog
/-! 63a:11–12. The flags mark an offering lacking time in itself and one lacking time because of its owners. The mishna exempts both; an offering lacking neither is not exempt on this ground. The Gemara lists four: the zav, the zava, the woman after childbirth and the leper, who brought their offerings before the proper day; each such offering is exempt outside. -/
namespace Talmud.LackingTimeByBodyOrOwner
open Catalog

def paragraph11 : List String := ["ואפי'", "לשמו", "והתנן", "מחוסר", "זמן", "בין", "בגופו", "בין", "בבעלים"]
def paragraph12 : List String := ["ואיזהו", "מחוסר", "זמן", "בבעלים", "הזב", "והזבה", "והיולדת", "והמצורע"]

def words : List String := paragraph11 ++ paragraph12
abbrev exemptOutside (lacksTimeBody lacksTimeOwner : Bool) : Bool := lacksTimeBody || lacksTimeOwner
abbrev ownerClasses : List String := ["zav", "zava", "yoledet", "metzora"]

theorem textualCase (o b : Bool) :
    ((words.drop 3).take 6 = ["מחוסר", "זמן", "בין", "בגופו", "בין", "בבעלים"]) ∧
    (exemptOutside true o = true ∧ exemptOutside b true = true ∧ exemptOutside false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence  :
    ((words.drop 13).take 4 = ["הזב", "והזבה", "והיולדת", "והמצורע"]) ∧
    (ownerClasses.length = 4 ∧ exemptOutside false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LackingTimeByBodyOrOwner
