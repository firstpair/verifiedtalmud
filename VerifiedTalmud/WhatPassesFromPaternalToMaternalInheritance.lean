import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:12. Rabbi Yannai answers Rabbi Yehuda Nesia about precedence. The aligned text and 111a:11 identify the speakers. Leave the questioner’s generation open. Compare two scopes of the analogy. The double share is a proposed consequence of extending the comparison, challenged in the continuation. Hold the other qualifications fixed. -/
namespace Talmud.WhatPassesFromPaternalToMaternalInheritance
open Catalog

def words : List String := ["בעא", "מיניה", "מנין", "לבן", "שקודם", "לבת", "בנכסי", "האם", "אמר", "ליה", "דכתיב", "מטות", "מקיש", "מטה", "האם", "למטה", "האב", "מה", "מטה", "האב", "בן", "קודם", "לבת", "אף", "מטה", "האם", "בן", "קודם", "לבת", "א\"ל", "אי", "מה", "מטה", "האב", "בכור", "נוטל", "פי", "שנים", "אף", "מטה", "האם", "בכור", "נוטל", "פי", "שנים"]

abbrev inherit1551 (transferPriority transferDouble firstborn : Bool) := (transferPriority,transferDouble && firstborn)
def inPassage (p : Person) : Bool := [«yehuda-nesia-yannai-inheritance»,«rabbi-yannai»].contains p

theorem textualCase (f : Bool) :
    (inPassage «yehuda-nesia-yannai-inheritance» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 17).take 12 = ["מה", "מטה", "האב", "בן", "קודם", "לבת", "אף", "מטה", "האם", "בן", "קודם", "לבת"]) ∧
    ((inherit1551 true true f).1 = (inherit1551 true false f).1 ∧ (inherit1551 true false f).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «yehuda-nesia-yannai-inheritance» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 15 = ["אי", "מה", "מטה", "האב", "בכור", "נוטל", "פי", "שנים", "אף", "מטה", "האם", "בכור", "נוטל", "פי", "שנים"]) ∧
    (inherit1551 true true f ≠ inherit1551 true false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhatPassesFromPaternalToMaternalInheritance
