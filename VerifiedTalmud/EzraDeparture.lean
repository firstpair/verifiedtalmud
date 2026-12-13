import VerifiedTalmud.Catalog
/-! 69b:2. Rabbi Elazar’s inference from the point of departure. -/
namespace Talmud.EzraDeparture
open Catalog

def words : List String := ["מאי", "איריא", "דתני", "עלו", "מבבל", "נתני", "עלו", "לארץ", "ישראל", "מסייע", "ליה", "לרבי", "אלעזר", "דאמר", "ר'", "אלעזר", "לא", "עלה", "עזרא", "מבבל", "עד", "שעשאה", "כסולת", "נקיה", "ועלה"]

def account (a b : Person) := if (a,b) = («rabbi-elazar-b-pedat»,«ezra») then words.drop 16 else []
theorem direction : (words.drop 3).take 2 = ["עלו","מבבל"] ∧
    (words.drop 6).take 3 = ["עלו","לארץ","ישראל"] ∧
    (account «rabbi-elazar-b-pedat» «ezra»).take 4 = ["לא","עלה","עזרא","מבבל"] := by decide
theorem returnToOrigin : (account «rabbi-elazar-b-pedat» «ezra»)[3]? = words[4]? ∧ (account «rabbi-elazar-b-pedat» «ezra»)[3]? ≠ words[7]? ∧
    (account «rabbi-elazar-b-pedat» «ezra»).drop 4 = ["עד","שעשאה","כסולת","נקיה","ועלה"] := by decide

end Talmud.EzraDeparture
