import VerifiedTalmud.Catalog
/-! 3:3:9. Model only the distinction between produce still requiring separation and the portion already caught by the boundary. The ruling itself is not reconstructed here. The two flags are tested independently to expose the separate positive requirement. -/
namespace Talmud.JacobDemaiQualification
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הֲלָכָה", "כְדִבְרֵי", "הַתַּלְמִיד.", "אָמַר", "רִבִּי", "זְעִירָה", "וּבִלְבַד", "בְּפֵירוֹת", "שֶׁהֵן", "טְבוּלִין", "לִדְמַיי.", "הָא", "דְּמַי", "עַצְמוֹ", "כְּבָר", "תְּפָשָׂתוֹ", "מְחִיצָה."]

abbrev withinScope (pending alreadyCaught : Bool) := pending = true ∧ alreadyCaught = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 1).take 1 = ["יַעֲקֹב"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 1 = ["יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 3 = ["הֲלָכָה", "כְדִבְרֵי", "הַתַּלְמִיד."] ∧
     (words.drop 14).take 5 = ["וּבִלְבַד", "בְּפֵירוֹת", "שֶׁהֵן", "טְבוּלִין", "לִדְמַיי."] ∧
     (words.drop 22).take 3 = ["כְּבָר", "תְּפָשָׂתוֹ", "מְחִיצָה."]) ∧
    ((withinScope p false ∧ ¬ withinScope p true) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 4 = ["בְּפֵירוֹת", "שֶׁהֵן", "טְבוּלִין", "לִדְמַיי."] ∧
     (words.drop 19).take 6 = ["הָא", "דְּמַי", "עַצְמוֹ", "כְּבָר", "תְּפָשָׂתוֹ", "מְחִיצָה."]) ∧
    ((¬ withinScope p c ∧ c = false) ↔ p = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.JacobDemaiQualification
