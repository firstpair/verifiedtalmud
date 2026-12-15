import VerifiedTalmud.Catalog
/-! 119a:18–19. The first flag marks a seed that people take out to sow in its shell, the second that the shell is attached. Wheat, barley and lentils are sown in their shells, so the shell counts with the seed. Rabbi Yishmael is the Tanna rabbi-yishmael-b-elisha. The first flag marks food of a bean-bulk, the second a distinct entity such as a whole grain. A distinct entity is different: its shell protects it even when it is smaller. -/
namespace Talmud.SeedInItsShellAndADistinctEntity
open Catalog

def paragraph18 : List String := ["ת\"ש", "דתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע", "(אשר", "יזרע)", "כדרך", "שבני", "אדם", "מוציאין", "חטה", "בקליפתה", "ושעורה", "בקליפתה", "ועדשים", "בקליפתן"]
def paragraph19 : List String := ["בריה", "שאני"]

def words : List String := paragraph18 ++ paragraph19
abbrev includesShell (sownWithShell attached : Bool) : Bool := sownWithShell && attached
abbrev protectionCounts (beanBulk distinctEntity : Bool) : Bool := beanBulk || distinctEntity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 6 = ["כדרך", "שבני", "אדם", "מוציאין", "חטה", "בקליפתה"]) ∧
    (includesShell true a = a ∧ includesShell false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 2 = ["בריה", "שאני"]) ∧
    (protectionCounts true d = true ∧ protectionCounts false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SeedInItsShellAndADistinctEntity
