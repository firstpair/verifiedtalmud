import VerifiedTalmud.Catalog
/-! 15b:14. Against Ilfa’s dilemma and the rule of Rabbi Yannai’s school, the cited Mishnah denies connection for a stream, liquid on a slope and mere wetness, for either direction of ritual status. The next exchange distinguishes moisture that can wet another surface. Only that case passes this preliminary connection test. No general ruling on partial washing follows here. -/
namespace Talmud.ResidualDampnessAndHandwashing
open Catalog

def words : List String := ["וכי", "איכא", "משקה", "טופח", "מאי", "הוי", "והתנן"]

def context15bp11 : List String := ["בעי", "אילפא", "ידים", "טהורות", "לחצאין", "או", "אין", "טהורות", "לחצאין", "היכי", "דמי", "אילימא", "דקא", "משו", "בי", "תרי", "מרביעית", "והא", "תנן", "מרביעית", "נוטלין", "לידים", "לאחד", "ואפי'", "לשנים"]
def context15bp13 : List String := ["ואלא", "דקא", "משי", "פלגא", "פלגא", "דידיה", "והאמרי", "דבי", "ר'", "ינאי", "ידים", "אין", "טהורות", "לחצאין", "לא", "צריכא", "דאיכא", "משקה", "טופח"]
def context16ap1 : List String := ["הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור", "לא", "לטומאה", "ולא", "לטהרה"]
def context16ap2 : List String := ["לא", "צריכא", "דאיכא", "טופח", "להטפיח", "הא", "נמי", "תנינא", "טופח", "להטפיח", "חיבור"]
inductive Medium where
  | stream | slope | damp | transferable
  deriving DecidableEq
def connection (m : Medium) := m == .transferable
def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((context15bp11.drop 1).take 1 = ["אילפא"]) else
  if p = «rabbi-yannai» then decide ((context15bp13.drop 7).take 3 = ["דבי", "ר'", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 6 = ["וכי", "איכא", "משקה", "טופח", "מאי", "הוי"]) ∧
    (((context15bp13.drop 10).take 4 = ["ידים", "אין", "טהורות", "לחצאין"] ∧ (context16ap1.drop 0).take 10 = ["הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור", "לא", "לטומאה", "ולא", "לטהרה"]) ∧ (connection .stream = false ∧ connection .slope = false ∧ connection .damp = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Medium) :
    (inPassage «ilfa» = true ∧
     (words.drop 6).take 1 = ["והתנן"]) ∧
    (((context16ap1.drop 0).take 10 = ["הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור", "לא", "לטומאה", "ולא", "לטהרה"] ∧ (context16ap2.drop 8).take 3 = ["טופח", "להטפיח", "חיבור"]) ∧ (connection m = true ↔ m = .transferable)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ResidualDampnessAndHandwashing
