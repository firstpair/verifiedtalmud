import VerifiedTalmud.Catalog
/-! 84b:11–12. The house of the Nasi had seized the orphans’ maidservant from an alley and three sages approved; Rabbi Abba recalls that Reish Lakish reversed such a ruling. Rabbi Ḥanina bar Pappi is linked to the catalog entry spelled that way. Rav Pappa and Rav Huna son of Rav Yehoshua apply Rabbi Yoḥanan’s rule to the agent of Yeimar bar Ḥashu, who has no catalog entry: a seizure that harms other creditors does not acquire. -/
namespace Talmud.SeizingForACreditor
open Catalog

def paragraph11 : List String := ["דבי", "נשיאה", "תפוס", "אמתא", "דיתמי", "מסימטא", "יתיב", "ר'", "אבהו", "ור'", "חנינא", "בר", "פפי", "ור'", "יצחק", "נפחא", "ויתיב", "רבי", "אבא", "גבייהו", "אמר", "להו", "שפיר", "תפסיתוה", "אמר", "להו", "ר'", "אבא", "משום", "דבי", "נשיאה", "נינהו", "מחנפיתו", "להו", "והא", "דון", "דייני", "כר'", "טרפון", "ואהדריה", "ריש", "לקיש", "עובדא", "מינייהו"]
def paragraph12 : List String := ["יימר", "בר", "חשו", "הוה", "מסיק", "ביה", "זוזי", "בההוא", "גברא", "שכיב", "ושביק", "ארבא", "א\"ל", "לשלוחיה", "זיל", "תפסה", "ניהליה", "אזל", "תפסה", "פגעו", "ביה", "רב", "פפא", "ורב", "הונא", "ברי'", "דרב", "יהושע", "אמרו", "ליה", "את", "תופס", "לב\"ח", "במקום", "שחב", "לאחרים", "ואמר", "רבי", "יוחנן", "התופס", "לבע\"ח", "במקום", "שחב", "לאחרים"]

def words : List String := paragraph11 ++ paragraph12
abbrev stands (ruledLikeTarfon reversed : Bool) := ruledLikeTarfon && !reversed
abbrev acquires (agentSeizes harmsOthers : Bool) := agentSeizes && !harmsOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אבהו"]) else
  if p = «rabbi-hanina-b-pappa1» then decide ((words.drop 10).take 3 = ["חנינא", "בר", "פפי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 14).take 2 = ["יצחק", "נפחא"]) else
  if p = «rabbi-abba» then decide ((words.drop 17).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 38).take 1 = ["טרפון"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 40).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-pappa» then decide ((words.drop 65).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 67).take 2 = ["ורב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 81).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-pappa1» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 5 = ["ואהדריה", "ריש", "לקיש", "עובדא", "מינייהו"]) ∧
    (stands true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-pappa1» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 72).take 4 = ["אמרו", "ליה", "את", "תופס"] ∧
     (words.drop 77).take 7 = ["במקום", "שחב", "לאחרים", "ואמר", "רבי", "יוחנן", "התופס"]) ∧
    (acquires a h = true ↔ (a = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.SeizingForACreditor
