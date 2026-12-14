import VerifiedTalmud.Catalog
/-! 15a:8–9. He touched her within the day before she saw blood. That counts only if impurity reaches back a day. The author of the ruling, Rabbi Yehuda son of Rabban Yoḥanan ben Zakkai, has no catalog entry. On Shammai’s view her own time is enough. On the other view impurity reaches back twenty-four hours. -/
namespace Talmud.HusbandWhoEntersTheSanctuary
open Catalog

def paragraph8 : List String := ["רבי", "יהודה", "בנו", "של", "רבן", "יוחנן", "בן", "זכאי", "אומר", "בעלה", "נכנס", "להיכל", "ומקטיר", "קטורת", "ותיפוק", "ליה", "דהוה", "נוגע", "במעת", "לעת", "שבנדה"]
def paragraph9 : List String := ["הוא", "דאמר", "כשמאי", "דאמר", "כל", "הנשים", "דיין", "שעתן"]

def words : List String := paragraph8 ++ paragraph9
abbrev husbandImpure (retroactiveDay touchedWithinDay : Bool) := retroactiveDay && touchedWithinDay
abbrev impureFrom (shammaiView : Bool) (seen back : Nat) : Nat := if shammaiView then seen else seen - back

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 23).take 2 = ["כשמאי", "דאמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shammai» = true ∧
     (words.drop 14).take 7 = ["ותיפוק", "ליה", "דהוה", "נוגע", "במעת", "לעת", "שבנדה"]) ∧
    (husbandImpure r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «shammai» = true ∧
     (words.drop 25).take 4 = ["כל", "הנשים", "דיין", "שעתן"]) ∧
    (impureFrom true 30 24 = 30 ∧ impureFrom false 30 24 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandWhoEntersTheSanctuary
