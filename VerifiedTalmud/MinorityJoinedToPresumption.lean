import VerifiedTalmud.Catalog
/-! 18b:10–12. Rabbi Meir (ר״מ) joins the minority of children who do not touch to the dough’s presumption of purity, weakening the majority; the Rabbis ignore the minority. The flags mark the joining of the minority and the presumption of purity. Reish Lakish in the name of Rabbi Oshaya: yes; Rabbi Yoḥanan: no, it is left in doubt. The flags mark the view of Rabbi Oshaya and the presumption that children touch. -/
namespace Talmud.MinorityJoinedToPresumption
open Catalog

def paragraph10 : List String := ["ואמרינן", "מאי", "טעמא", "דר\"מ", "קסבר", "רוב", "תינוקות", "מטפחין", "ומיעוט", "אין", "מטפחין", "ועיסה", "זו", "בחזקת", "טהורה", "עומדת", "סמוך", "מיעוטא", "לחזקה", "ואיתרע", "ליה", "רובא"]
def paragraph11 : List String := ["ורבנן", "מיעוטא", "כמאן", "דליתיה", "דמי", "ורובא", "וחזקה", "רובא", "עדיף"]
def paragraph12 : List String := ["ואמר", "ריש", "לקיש", "משום", "רבי", "אושעיא", "זו", "היא", "חזקה", "ששורפין", "עליה", "את", "התרומה", "ורבי", "יוחנן", "אמר", "אין", "זו", "חזקה", "ששורפין", "עליה", "את", "התרומה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev doughPure (minorityJoins presumptionPure : Bool) := minorityJoins && presumptionPure
abbrev burnTeruma (oshayaView presumption : Bool) := oshayaView && presumption

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 3 = ["טעמא", "דר\"מ", "קסבר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 3 = ["ריש", "לקיש", "משום"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 34).take 3 = ["משום", "רבי", "אושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 3 = ["סמוך", "מיעוטא", "לחזקה"]) ∧
    (doughPure true p = p ∧ doughPure false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 7 = ["זו", "היא", "חזקה", "ששורפין", "עליה", "את", "התרומה"]) ∧
    (burnTeruma true p = p ∧ burnTeruma false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MinorityJoinedToPresumption
