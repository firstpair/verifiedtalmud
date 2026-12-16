import VerifiedTalmud.Catalog
/-! 12:3:1. For the widow who invokes the stated right, an offer to maintain her at her paternal home fails regardless of its quality. Both maintenance and accommodation commensurate with her dignity are required. -/
namespace Talmud.TheWidowsDemandToRemain
open Catalog

def words : List String := ["משנה:", "אַלְמָנָה", "שֶׁאָמְרָה", "אֵי", "אֶפְשִׁי", "לָזוּז", "מִבֵּית", "בַּעֲלִי", "אֵין", "הַיּוֹרְשִׁין", "יְכוֹלִין", "לוֹמַר", "לָהּ", "לְכִי", "לְבֵית", "אָבִיךְ", "וְאָנוּ", "זָנִין", "אוֹתָךְ", "שָׁם.", "אֶלָּא", "זָנִין", "אוֹתָהּ", "וְנוֹתְנִין", "לָהּ", "מָדוֹר", "לְפִי", "כְבוֹדָהּ."]

abbrev satisfy383 (support remains fitting : Bool) := support && remains && fitting

theorem textualCase (q : Bool) :
    ((words.drop 13).take 7 = ["לְכִי", "לְבֵית", "אָבִיךְ", "וְאָנוּ", "זָנִין", "אוֹתָךְ", "שָׁם."]) ∧
    (satisfy383 true false q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (s q : Bool) :
    ((words.drop 21).take 7 = ["זָנִין", "אוֹתָהּ", "וְנוֹתְנִין", "לָהּ", "מָדוֹר", "לְפִי", "כְבוֹדָהּ."]) ∧
    (satisfy383 s true q = true ↔ s = true ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

end Talmud.TheWidowsDemandToRemain
