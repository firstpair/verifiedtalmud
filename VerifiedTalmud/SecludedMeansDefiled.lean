import VerifiedTalmud.Catalog
/-! 11b:3–4. Whether she had married another or only been betrothed, she is forbidden to her first husband. The flags mark marriage and betrothal. It means she had intercourse; “secluded” is a euphemism. The first flag marks seclusion, the second intercourse. -/
namespace Talmud.SecludedMeansDefiled
open Catalog

def paragraph3 : List String := ["וחכ\"א", "אחת", "זו", "ואחת", "זו", "אסורה", "אלא", "מה", "אני", "מקיים", "אחרי", "הוטמאה", "לרבות", "סוטה", "שנסתרה"]
def paragraph4 : List String := ["ומאי", "נסתרה", "נבעלה", "ואמאי", "קרי", "ליה", "נסתרה", "לישנא", "מעליא", "נקט", "נבעלה", "טומאה", "בהדיא", "כתיב", "בה", "(במדבר", "ה,", "יג)", "ונסתרה", "והיא", "נטמאה"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbidden (married betrothed : Bool) : Bool := married || betrothed
abbrev defiled (secluded intercourse : Bool) : Bool := intercourse

theorem textualCase  :
    ((words.drop 1).take 5 = ["אחת", "זו", "ואחת", "זו", "אסורה"]) ∧
    (forbidden false true = true ∧ forbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 15).take 3 = ["ומאי", "נסתרה", "נבעלה"]) ∧
    (defiled s true = true ∧ defiled true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecludedMeansDefiled
