import VerifiedTalmud.Catalog
/-! 106a:2–3. Read the account as three stages separated by withdrawal and return. Only instruction during visits is tracked. Use the aligned assignment of the major order to the earlier period and the minor order to the resumed lessons. -/
namespace Talmud.TheTwoOrdersOfElijah
open Catalog

def paragraph2 : List String := ["רב", "ענן", "הוה", "רגיל", "אליהו", "דאתי", "גביה", "דהוה", "מתני", "ליה", "סדר", "דאליהו", "כיון", "דעבד", "הכי", "איסתלק", "יתיב", "בתעניתא", "ובעא", "רחמי", "ואתא", "כי", "אתא", "הוה", "מבעית", "ליה", "בעותי"]
def paragraph3 : List String := ["ועבד", "תיבותא", "ויתיב", "קמיה", "עד", "דאפיק", "ליה", "סידריה", "והיינו", "דאמרי", "סדר", "דאליהו", "רבה", "סדר", "אליהו", "זוטא"]

def words : List String := paragraph2 ++ paragraph3
inductive Stage where | before | absence | resumed deriving DecidableEq
inductive Volume where | major | minor deriving DecidableEq
abbrev taught : Stage → Option Volume | .before => some .major | .absence => none | .resumed => some .minor

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 2 = ["רב", "ענן"]) else
  if p = «elijah» then decide ((words.drop 4).take 1 = ["אליהו"]) else
  false

theorem textualCase (s : Stage) :
    (inPassage «rav-anan» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 15).take 1 = ["איסתלק"] ∧
     (words.drop 18).take 3 = ["ובעא", "רחמי", "ואתא"]) ∧
    (taught s = none ↔ s = .absence) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x y : Stage) (v : Volume) :
    (inPassage «rav-anan» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 37).take 6 = ["סדר", "דאליהו", "רבה", "סדר", "אליהו", "זוטא"]) ∧
    (taught x = some v → taught y = some v → x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases v <;> decide

end Talmud.TheTwoOrdersOfElijah
