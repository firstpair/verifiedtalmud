import VerifiedTalmud.Catalog
/-! 57a:3. The school of Menashe gives bloodshed a separate textual source. The first flag records whether a prior passage has already supplied it. The alternative reading takes the prohibition as established elsewhere and reads this passage as specifying the sanction. -/
namespace Talmud.WhatTheNoahideVerseContributes
open Catalog

def words : List String := ["שפיכות", "דמים", "דכתיב", "(בראשית", "ט,", "ו)", "שופך", "דם", "האדם", "וגו'", "ואידך", "קטלייהו", "הוא", "דקמגלי"]

abbrev prohibition814 (earlier here : Bool) := earlier || here

theorem textualCase (e : Bool) :
    ((words.drop 0).take 10 = ["שפיכות", "דמים", "דכתיב", "(בראשית", "ט,", "ו)", "שופך", "דם", "האדם", "וגו'"]) ∧
    (prohibition814 e true ≠ prohibition814 e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 10).take 4 = ["ואידך", "קטלייהו", "הוא", "דקמגלי"]) ∧
    (prohibition814 false true = prohibition814 true false ∧ prohibition814 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatTheNoahideVerseContributes
