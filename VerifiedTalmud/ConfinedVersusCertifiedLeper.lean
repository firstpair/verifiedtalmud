import VerifiedTalmud.Catalog
/-! 8b:6–8. Hair and garments. Shaving and birds. -/
namespace Talmud.ConfinedVersusCertifiedLeper
open Catalog

def paragraph6 : List String := ["מתני׳", "אין", "בין", "מצורע", "מוסגר", "למצורע", "מוחלט", "אלא", "פריעה", "ופרימה"]
def paragraph7 : List String := ["אין", "בין", "טהור", "מתוך", "הסגר", "לטהור", "מתוך", "החלט", "אלא", "תגלחת", "וצפרים:"]
def paragraph8 : List String := ["גמ׳", "הא", "לענין", "שילוח", "[וטומאה]", "זה", "וזה", "שוין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev differences5282 : Nat := 2

theorem textualCase  :
    ((words.drop 7).take 3 = ["אלא", "פריעה", "ופרימה"]) ∧
    (differences5282 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["אלא", "תגלחת", "וצפרים:"]) ∧
    (differences5282 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfinedVersusCertifiedLeper
