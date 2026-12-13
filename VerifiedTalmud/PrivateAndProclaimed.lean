import VerifiedTalmud.Catalog
/-! 3a:3. Rabbi Meir’s two scriptural excerpts. -/
namespace Talmud.PrivateAndProclaimed
open Catalog

def words : List String := ["תניא", "היה", "רבי", "מאיר", "אומר", "אדם", "עובר", "עבירה", "בסתר", "והקב\"ה", "מכריז", "עליו", "בגלוי", "שנאמר", "(במדבר", "ה,", "יד)", "ועבר", "עליו", "רוח", "קנאה", "ואין", "עבירה", "אלא", "לשון", "הכרזה", "שנאמר", "(שמות", "לו,", "ו)", "ויצו", "משה", "ויעבירו", "קול", "במחנה"]

def comparison (a b : Person) :=
  if (a,b) = («rabbi-meir»,«moses») then [words[17]!,words[32]!] else []
theorem verbs : comparison «rabbi-meir» «moses» = ["ועבר","ויעבירו"] ∧
    words.drop 30 = ["ויצו","משה","ויעבירו","קול","במחנה"] := by decide
theorem sequence : (words.drop 8).take 5 = ["בסתר","והקב\"ה","מכריז","עליו","בגלוי"] ∧
    (comparison «rabbi-meir» «moses»).Nodup ∧ words[13]? = words[26]? := by decide

end Talmud.PrivateAndProclaimed
