import VerifiedTalmud.Catalog
/-! 4:2:9. The first flag selects Rebbi Aqiba (false: the rabbis), the second the formulation “severity becomes leniency”. That formulation is Rebbi Aqiba’s. The flags are as before; the reverse formulation is the rabbis’. -/
namespace Talmud.SeverityBecomesLeniency
open Catalog

def words : List String := ["נִמְצָא", "חוּמְרוֹ", "קוּלּוֹ.", "אִית", "תַּנּוֹיֵי", "תַּנֵּי", "קוּלּוֹ", "חוּמְרוֹ.", "מָאן", "דְּאָמַר", "חוּמְרוֹ", "קוּלּוֹ", "רִבִּי", "עֲקִיבָה.", "קוּלּוֹ", "חוּמְרוֹ", "רַבָּנִין."]

abbrev severityFirst (akivaView saysSeverityFirst : Bool) := akivaView == saysSeverityFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 12).take 2 = ["רִבִּי", "עֲקִיבָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 6 = ["מָאן", "דְּאָמַר", "חוּמְרוֹ", "קוּלּוֹ", "רִבִּי", "עֲקִיבָה."]) ∧
    (severityFirst true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 3 = ["קוּלּוֹ", "חוּמְרוֹ", "רַבָּנִין."]) ∧
    (severityFirst false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeverityBecomesLeniency
