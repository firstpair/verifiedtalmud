import VerifiedTalmud.Catalog
/-! 9a:12. Within the cases of deficiency, compare disqualification throughout with the narrower reading restricted to complete loss. The proponent of validity argues that Rabbi Yehoshua would concede when some remains. The flag selects that interpretation. -/
namespace Talmud.WhatRemainsInTheReadingOfYehoshua
open Catalog

def words : List String := ["מאן", "דפסל", "כר'", "יהושע", "ומאן", "דמכשר", "עד", "כאן", "לא", "אמר", "רבי", "יהושע", "התם", "אלא", "דלא", "אישתייר", "אבל", "היכא", "דאישתייר", "אפי'", "ר'", "יהושע", "מודה", "ליה"]

abbrev rejects108 (narrow remains : Bool) := !narrow || !remains

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 4 = ["מאן", "דפסל", "כר'", "יהושע"] ∧
     (words.drop 6).take 10 = ["עד", "כאן", "לא", "אמר", "רבי", "יהושע", "התם", "אלא", "דלא", "אישתייר"]) ∧
    (rejects108 true r = rejects108 false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 8 = ["אבל", "היכא", "דאישתייר", "אפי'", "ר'", "יהושע", "מודה", "ליה"]) ∧
    (rejects108 n true = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhatRemainsInTheReadingOfYehoshua
