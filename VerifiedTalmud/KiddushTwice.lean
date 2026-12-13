import VerifiedTalmud.Catalog
/-! 29b:2. The two recitations described by Rav Ashi. -/
namespace Talmud.KiddushTwice
open Catalog

def words : List String := ["ת\"ש", "דאמר", "רב", "אשי", "כי", "הוינן", "בי", "רב", "פפי", "הוה", "מקדש", "לן", "וכי", "הוה", "אתי", "אריסיה", "מדברא", "הוה", "מקדש", "להו"]

def audiences (p q : Person) := if (p,q) = («rav-ashi»,«rav-pappi») then [words[11]!,words[19]!] else []
theorem recipients : audiences «rav-ashi» «rav-pappi» = ["לן","להו"] ∧
    (words.drop 9).take 2 = (words.drop 17).take 2 ∧ (words.drop 15).take 2 = ["אריסיה","מדברא"] := by decide
theorem repeats : (List.range words.length).filter (fun i => words[i]? == some "מקדש") = [10,18] ∧
    (audiences «rav-ashi» «rav-pappi»).Nodup := by decide

end Talmud.KiddushTwice
