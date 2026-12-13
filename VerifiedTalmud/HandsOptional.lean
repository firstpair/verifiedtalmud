import VerifiedTalmud.Catalog
/-! 33a:6. Voluntary laying of hands in the cited teaching. -/
namespace Talmud.HandsOptional
open Catalog

def words : List String := ["דתניא", "(ויקרא", "א,", "ב)", "דבר", "אל", "בני", "ישראל", "בני", "ישראל", "סומכין", "ואין", "בנות", "ישראל", "סומכות", "דברי", "רבי", "יהודה", "רבי", "יוסי", "ורבי", "שמעון", "אומרים", "נשים", "סומכות", "רשות:"]

def optional (p : Person) := if p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai» then words[25]? else if p = «rabbi-yehudah-b-ilai» then words[11]? else none
theorem views : optional «rabbi-yose-b-chalafta» = optional «shimon-bar-yochai» ∧ optional «rabbi-yehudah-b-ilai» = some "ואין" ∧
    words.drop 23 = ["נשים","סומכות","רשות:"] := by decide
theorem who (p : Person) : optional p = some "רשות:" ↔ p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai» := by
  unfold optional
  have a : words[25]? = some "רשות:" := by decide
  have b : words[11]? = some "ואין" := by decide
  rw [a,b]
  split <;> simp_all <;> grind

end Talmud.HandsOptional
