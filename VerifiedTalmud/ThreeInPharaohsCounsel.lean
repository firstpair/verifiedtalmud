import VerifiedTalmud.Catalog
/-! 11a:11–12. The first flag marks God bringing a flood, the second the Egyptians entering the water themselves. The oath covers only the first. Three: Balaam, Job and Jethro; Rabbi Ḥiyya bar Abba reports it. -/
namespace Talmud.ThreeInPharaohsCounsel
open Catalog

def paragraph11 : List String := ["אי", "נמי", "הוא", "אינו", "מביא", "אבל", "הן", "באין", "ונופלין", "בתוכו", "וכן", "הוא", "אומר", "(שמות", "יד,", "כז)", "ומצרים", "נסים", "לקראתו", "והיינו", "דא\"ר", "אלעזר", "מאי", "דכתיב", "(שמות", "יח,", "יא)", "כי", "בדבר", "אשר", "זדו", "עליהם", "בקדירה", "שבישלו", "בה", "נתבשלו", "מאי", "משמע", "דהאי", "זדו", "לישנא", "דקדירה", "הוא", "דכתיב", "(בראשית", "כה,", "כט)", "ויזד", "יעקב", "נזיד"]
def paragraph12 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "סימאי", "שלשה", "היו", "באותה", "עצה", "בלעם", "ואיוב", "ויתרו"]

def words : List String := paragraph11 ++ paragraph12
abbrev byWater (godBringsFlood theyEnter : Bool) : Bool := godBringsFlood || theyEnter
abbrev counselors : List Person := [«balaam», «job-of-uz», «yitro»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 20).take 3 = ["דא\"ר", "אלעזר", "מאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 50).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «rebbi-simai» then decide ((words.drop 54).take 3 = ["א\"ר", "סימאי", "שלשה"]) else
  if p = «balaam» then decide ((words.drop 60).take 2 = ["בלעם", "ואיוב"]) else
  if p = «job-of-uz» then decide ((words.drop 61).take 2 = ["ואיוב", "ויתרו"]) else
  if p = «yitro» then decide ((words.drop 62).take 1 = ["ויתרו"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «balaam» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 2).take 8 = ["הוא", "אינו", "מביא", "אבל", "הן", "באין", "ונופלין", "בתוכו"]) ∧
    (byWater false true = true ∧ (byWater g e = false ↔ g = false ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «balaam» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 56).take 7 = ["שלשה", "היו", "באותה", "עצה", "בלעם", "ואיוב", "ויתרו"]) ∧
    (counselors.length = 3 ∧ «job-of-uz» ∈ counselors ∧ «yitro» ∈ counselors) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeInPharaohsCounsel
