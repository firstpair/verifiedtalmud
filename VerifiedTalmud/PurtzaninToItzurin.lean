import VerifiedTalmud.Catalog
/-! 39a:2. The flags mark Rabbi Yosei’s and Rabbi Yehuda’s readings of ḥartzan and zag; translating ḥartzan as seeds and zag as skins follows Rabbi Yosei and not Rabbi Yehuda. Rabbi Elazar ben Azarya’s ruling opens the paragraph. On Rabbi Yehuda’s reading ḥartzan is the skin, so the translation’s order does not follow him. -/
namespace Talmud.PurtzaninToItzurin
open Catalog

def words : List String := ["רבי", "אלעזר", "בן", "עזריה", "אומר", "כו':", "אמר", "רב", "יוסף", "כמאן", "מתרגמינן", "מפורצנין", "ועד", "עיצורין", "כר'", "יוסי:"]

abbrev hartzanIsSeed (followsYose followsYehuda : Bool) := followsYose && !followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 0).take 5 = ["רבי", "אלעזר", "בן", "עזריה", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["כר'", "יוסי:"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 3 = ["מפורצנין", "ועד", "עיצורין"]) ∧
    (hartzanIsSeed true y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 2 = ["כר'", "יוסי:"]) ∧
    (hartzanIsSeed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurtzaninToItzurin
