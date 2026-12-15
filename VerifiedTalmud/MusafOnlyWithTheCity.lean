import VerifiedTalmud.Catalog
/-! 30b:1–2. Only once, when the king’s army came and there was no communal prayer, so he was an individual without a city quorum; the flags mark praying alone and the presence of the quorum. He sent him out, since the halakha does not follow Rabbi Yehuda in the name of Rabbi Elazar ben Azarya, who made the individual’s obligation depend on a city quorum. Rabbi Ḥanina Kara is taken as the catalog’s Rabbi Ḥananya Kara (spelling variant). -/
namespace Talmud.MusafOnlyWithTheCity
open Catalog

def paragraph1 : List String := ["בנהרדעא", "לבר", "מההוא", "יומא", "דאתא", "פולמוסא", "דמלכא", "למתא", "ואטרידו", "רבנן", "ולא", "צלו", "וצלי", "לי", "ביחיד", "והואי", "יחיד", "שלא", "בחבר", "עיר"]
def paragraph2 : List String := ["יתיב", "רבי", "חנינא", "קרא", "קמיה", "דר'", "ינאי", "ויתיב", "וקאמר", "הלכה", "כר'", "יהודה", "שאמר", "משום", "ר'", "אלעזר", "בן", "עזריה", "א\"ל", "פוק", "קרא", "קראיך", "לברא", "דאין", "הלכה", "כרבי", "יהודה", "שאמר", "משום", "ראב\"ע"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsMusaf (individual cityQuorum : Bool) : Bool := !individual || cityQuorum

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananya-kara» then decide ((words.drop 21).take 3 = ["רבי", "חנינא", "קרא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 25).take 2 = ["דר'", "ינאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["כר'", "יהודה"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 34).take 4 = ["ר'", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rabbi-hananya-kara» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 15).take 5 = ["והואי", "יחיד", "שלא", "בחבר", "עיר"]) ∧
    (needsMusaf true false = false ∧ needsMusaf false q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbi-hananya-kara» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 43).take 4 = ["דאין", "הלכה", "כרבי", "יהודה"]) ∧
    (needsMusaf true q = q) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.MusafOnlyWithTheCity
