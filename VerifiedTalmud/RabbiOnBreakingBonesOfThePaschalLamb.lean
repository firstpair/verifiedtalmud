import VerifiedTalmud.Catalog
/-! 84a:15–16. The Sages say “in it”: a valid Paschal lamb and not a disqualified one; Rabbi (Yehuda HaNasi) says whatever is fit to be eaten. The flags mark validity and edibility. Rabbi Yirmeya says a Paschal lamb brought in impurity is the difference: it is valid but may not be eaten by the impure. -/
namespace Talmud.RabbiOnBreakingBonesOfThePaschalLamb
open Catalog

def paragraph15 : List String := ["ת\"ר", "ועצם", "לא", "תשברו", "בו", "בו", "בכשר", "ולא", "בפסול", "ר'", "אומר", "(שמות", "יב,", "מו)", "בבית", "אחד", "יאכל", "ועצם", "לא", "תשברו", "בו", "כל", "הראוי", "לאכילה", "יש", "בו", "משום", "שבירת", "עצם", "ושאין", "ראוי", "לאכילה", "אין", "בו", "משום", "שבירת", "עצם"]
def paragraph16 : List String := ["מאי", "בינייהו", "א\"ר", "ירמיה", "פסח", "הבא", "בטומאה", "איכא", "בינייהו", "למ\"ד", "כשר"]

def words : List String := paragraph15 ++ paragraph16
abbrev boneProhibition (p : Person) (valid edible : Bool) : Bool := if p = «rabi» then edible else valid

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["ר'", "אומר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 39).take 2 = ["א\"ר", "ירמיה"]) else
  false

theorem textualCase (v e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 21).take 8 = ["כל", "הראוי", "לאכילה", "יש", "בו", "משום", "שבירת", "עצם"]) ∧
    (boneProhibition «rabi» v e = e) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 41).take 5 = ["פסח", "הבא", "בטומאה", "איכא", "בינייהו"]) ∧
    (boneProhibition «rabi» true false = false ∧ boneProhibition «rabbi-yirmeyah» true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiOnBreakingBonesOfThePaschalLamb
