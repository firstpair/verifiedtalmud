import VerifiedTalmud.Catalog
/-! 30a:3. Rava reports a particular instruction in Rav Naḥman’s house. -/
namespace Talmud.AfterSevenDays
open Catalog

def words : List String := ["הני", "מילי", "בעיניה", "אבל", "על", "ידי", "תערובת", "לא", "ואזדא", "רבא", "לטעמיה", "דאמר", "רבא", "כי", "הוינן", "בי", "רב", "נחמן", "כי", "הוו", "נפקי", "שבעה", "יומי", "דפסחא", "אמר", "לן", "פוקו", "וזבינו", "חמירא", "דבני", "חילא:"]

def timeOf (p q : Person) := if (p,q) = («rava»,«rav-nachman-b-yaakov») then (words.drop 20).take 4 else []
theorem time : timeOf «rava» «rav-nachman-b-yaakov» = ["נפקי","שבעה","יומי","דפסחא"] ∧
    (words.drop 26).take 3 = ["פוקו","וזבינו","חמירא"] := by decide
theorem order : (words.drop 20).take 9 = timeOf «rava» «rav-nachman-b-yaakov» ++ ["אמר","לן","פוקו","וזבינו","חמירא"] := by decide

end Talmud.AfterSevenDays
