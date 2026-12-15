import VerifiedTalmud.Catalog
/-! 1:2:7. The predicate records only the described transfer with corresponding consumption of demai. Hoshaia’s question about a small loss is distinct. His unqualified name is left unresolved. Certainty bars the transfer to the am haaretz even if the same counterpart is proposed. -/
namespace Talmud.CertainProduceAndTheDemaiAllowance
open Catalog

def words : List String := ["רִבִּי", "הוֹשַׁעְיָא", "בְּעִי", "מָהוּ", "לְאַבֵּד", "כָּל", "שֶׁהוּא", "וּלְאַבֵּד.", "וְנוֹתְנוֹ", "לְעַם", "הָאָרֶץ", "לוֹכַל", "כְּנֶגְדּוֹ", "בִדְמַאי.", "הָא", "בְּוַדַּאי", "לֹא", "שֶׁאֵין", "מוֹסְרִין", "וַדַּאי", "לְעַם", "הָאָרֶץ."]

abbrev allowed (certain paired : Bool) := !certain && paired

theorem textualCase (p : Bool) :
    ((words.drop 8).take 6 = ["וְנוֹתְנוֹ", "לְעַם", "הָאָרֶץ", "לוֹכַל", "כְּנֶגְדּוֹ", "בִדְמַאי."]) ∧
    (allowed false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 8 = ["הָא", "בְּוַדַּאי", "לֹא", "שֶׁאֵין", "מוֹסְרִין", "וַדַּאי", "לְעַם", "הָאָרֶץ."]) ∧
    (allowed true p = false ∧ allowed false true ≠ allowed true true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CertainProduceAndTheDemaiAllowance
