import VerifiedTalmud.Catalog
/-! 6b:5. A baraita lists highways, great plazas, open alleys and the desert. The first flag is the desert; the second that Israel is encamped there. Places other than the desert are public domain regardless. The desert was a public domain when Israel encamped in it, not nowadays. -/
namespace Talmud.DesertAsPublicDomain
open Catalog

def words : List String := ["ולחשוב", "נמי", "מדבר", "דהא", "תניא", "איזו", "היא", "ר\"ה", "סרטיא", "ופלטיא", "גדולה", "ומבואות", "המפולשין", "והמדבר", "אמר", "אביי", "לא", "קשיא", "כאן", "בזמן", "שישראל", "שרויין", "במדבר", "כאן", "בזמן", "הזה:"]

abbrev publicDomain (desert israelEncamped : Bool) := !desert || israelEncamped

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 9 = ["איזו", "היא", "ר\"ה", "סרטיא", "ופלטיא", "גדולה", "ומבואות", "המפולשין", "והמדבר"]) ∧
    (publicDomain false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 11 = ["אמר", "אביי", "לא", "קשיא", "כאן", "בזמן", "שישראל", "שרויין", "במדבר", "כאן", "בזמן"]) ∧
    (publicDomain true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DesertAsPublicDomain
