import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12:1:10. A true flag means the practice is confirmed in reply to the question. A true flag means the teacher himself bent. -/
namespace Talmud.BendingPrecedent
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "מְחַוֵּי", "לְרִבִּי", "בָּא", "רִבִּי", "יִצְחָק", "כֶּפֶף.", "אָמַר", "לֵהּ.", "וְעָבְדִין", "כֵּן.", "אָמַר", "לֵיהּ.", "וְעָבְדִין.", "אָמַר", "לֵיהּ.", "הָא", "רַבָּן", "כְּפָף."]

abbrev done (confirmed : Bool) := confirmed
abbrev precedent (teacherBent : Bool) := teacherBent

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-abba» then decide ((words.drop 3).take 2 = ["לְרִבִּי", "בָּא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 5).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 10).take 2 = ["וְעָבְדִין", "כֵּן."] ∧
     (words.drop 14).take 1 = ["וְעָבְדִין."]) ∧
    (done c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 17).take 3 = ["הָא", "רַבָּן", "כְּפָף."]) ∧
    (precedent t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BendingPrecedent
