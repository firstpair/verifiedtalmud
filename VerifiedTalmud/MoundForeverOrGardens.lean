import VerifiedTalmud.Catalog
/-! 111b:13. The first flag marks rebuilding as a city, the second planting gardens and orchards. Rabbi Yose haGelili forbids both. Rabbi Akiva (abbreviated ר"ע in the Hebrew and not modeled as a person) forbids only rebuilding it as before, so gardens are permitted. -/
namespace Talmud.MoundForeverOrGardens
open Catalog

def words : List String := ["(דברים", "יג,", "יז)", "והיתה", "תל", "עולם", "לא", "תעשה", "גנות", "ופרדסים", "דברי", "ר'", "יוסי", "הגלילי", "ר\"ע", "אומר", "לא", "תבנה", "עוד", "לכמות", "שהיתה", "אינה", "נבנית", "אבל", "נעשית", "היא", "גנות", "ופרדסים", "ולא", "ידבק", "בידך", "מאומה", "מן", "החרם", "שכל", "זמן", "שהרשעים", "בעולם", "חרון", "אף", "בעולם", "אבדו", "רשעים", "מן", "העולם", "נסתלק", "חרון", "אף", "מן", "העולם:"]

abbrev allowedYoseHaGelili (rebuild garden : Bool) := !rebuild && !garden
abbrev allowedAkiva (rebuild garden : Bool) := !rebuild && garden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 11).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (r g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 6).take 4 = ["לא", "תעשה", "גנות", "ופרדסים"]) ∧
    (allowedYoseHaGelili r g = true ↔ (r = false ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 23).take 5 = ["אבל", "נעשית", "היא", "גנות", "ופרדסים"]) ∧
    (allowedAkiva false true = true ∧ allowedAkiva true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MoundForeverOrGardens
