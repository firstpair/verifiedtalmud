import VerifiedTalmud.Catalog
/-! 2:2:3. Weak point. From there. -/
namespace Talmud.JerusalemsWeakPoint
open Catalog

def words : List String := ["מִפְּנֵי", "שֶׁהָיְתָה", "תּוֹרְפַת", "יְרושָׁלִַם", "שָׁם", "וְהָיְתָה", "יְכוֹלָה", "לְהִיכָּבֵשׁ", "מִשָּׁם."]

abbrev weak4763 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מִפְּנֵי", "שֶׁהָיְתָה", "תּוֹרְפַת", "יְרושָׁלִַם", "שָׁם"]) ∧
    (weak4763 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["וְהָיְתָה", "יְכוֹלָה", "לְהִיכָּבֵשׁ", "מִשָּׁם."]) ∧
    (weak4763 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JerusalemsWeakPoint
