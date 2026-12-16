import VerifiedTalmud.Catalog
/-! 2b:29. The Rabbis count the sister independently of the paternal and maternal aunts in one lapse. Each prohibited relationship contributes a distinct liability. -/
namespace Talmud.ThreeKinshipLiabilities
open Catalog

def words : List String := ["ורבנן", "נמי", "תיפוק", "להו", "מואל", "אשה", "בנדת", "טומאתה", "אין", "ה\"נ", "אלא", "כרת", "דאחותו", "למאי", "אתא", "מיבעי", "ליה", "לחלק", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו"]

abbrev kin173 (s p m : Bool) := s.toNat + p.toNat + m.toNat

theorem textualCase (p m : Bool) :
    ((words.drop 10).take 5 = ["אלא", "כרת", "דאחותו", "למאי", "אתא"] ∧
     (words.drop 17).take 9 = ["לחלק", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו"]) ∧
    (kin173 true p m = kin173 false p m + 1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem consequence  :
    ((words.drop 17).take 9 = ["לחלק", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו"]) ∧
    (kin173 true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeKinshipLiabilities
