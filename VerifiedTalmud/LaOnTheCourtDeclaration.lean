import VerifiedTalmud.Catalog
/-! 9:3:6. The test isolates the stated venue condition. The catalog indexes La under Ila of Jerusalem. Both elements are needed for a declaration in court. The fragment does not specify the rest of the case. -/
namespace Talmud.LaOnTheCourtDeclaration
open Catalog

def words : List String := ["וְכֵן", "הָאִשָׁה", "כול׳.", "אָמַר", "רִבִּי", "לָא.", "אָמְרָה", "בְּבֵית", "דִּין."]

abbrev meetsCondition (declared court : Bool) := declared && court

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 4).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 3).take 6 = ["אָמַר", "רִבִּי", "לָא.", "אָמְרָה", "בְּבֵית", "דִּין."]) ∧
    (meetsCondition true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 0).take 3 = ["וְכֵן", "הָאִשָׁה", "כול׳."] ∧
     (words.drop 6).take 3 = ["אָמְרָה", "בְּבֵית", "דִּין."]) ∧
    (meetsCondition b false = false ∧ meetsCondition false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LaOnTheCourtDeclaration
