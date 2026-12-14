import VerifiedTalmud.Catalog
/-! 10:1:7. The two cases are those where the witnesses’ hand and the text differ. In each the text’s script is followed. Rabbi Yitzḥak, left unlinked, does not use the signer’s own name. He gauges by the words “king and son of king.” -/
namespace Talmud.SignatureScriptGauge
open Catalog

def words : List String := ["חִזְקִיָה", "אָמַר.", "וּבִלְבַד", "לְקוּלָּא.", "שֶׁאִם", "הָיָה", "חוֹתָם", "יְדֵי", "הָעֵדִים", "דַּק", "וְהַכְּתָב", "גַּס", "הוֹלְכִין", "אַחַר", "הַגַּס.", "חוֹתָם", "יְדֵי", "הָעֵדִים", "גַּס", "וְהַכְּתָב", "דַּק", "הוֹלְכִין", "אַחַר", "הַדַּק.", "אָמַר", "רִבִּי", "יִצְחָק", "אִין", "הֲוָה", "כְגוֹן", "יוֹסֵי", "בֶּן", "יַנַּאי", "מְשַׁעֲרִין", "כְּדֵי", "מֶלֶךְ", "וּבֶן", "מֶלֶךְ."]

abbrev differ (signatureThick textThick : Bool) := signatureThick != textThick
abbrev standardGauge (shortName ownWidth : Bool) := shortName && !ownWidth

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 2 = ["חִזְקִיָה", "אָמַר."]) else
  if p = «yose-b-yannai» then decide ((words.drop 30).take 3 = ["יוֹסֵי", "בֶּן", "יַנַּאי"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «yose-b-yannai» = true ∧
     (words.drop 6).take 9 = ["חוֹתָם", "יְדֵי", "הָעֵדִים", "דַּק", "וְהַכְּתָב", "גַּס", "הוֹלְכִין", "אַחַר", "הַגַּס."] ∧
     (words.drop 15).take 9 = ["חוֹתָם", "יְדֵי", "הָעֵדִים", "גַּס", "וְהַכְּתָב", "דַּק", "הוֹלְכִין", "אַחַר", "הַדַּק."]) ∧
    (differ s t = true ↔ (s = false ∧ t = true) ∨ (s = true ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (n o : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «yose-b-yannai» = true ∧
     (words.drop 27).take 11 = ["אִין", "הֲוָה", "כְגוֹן", "יוֹסֵי", "בֶּן", "יַנַּאי", "מְשַׁעֲרִין", "כְּדֵי", "מֶלֶךְ", "וּבֶן", "מֶלֶךְ."]) ∧
    (standardGauge n o = true ↔ n = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases o <;> decide

end Talmud.SignatureScriptGauge
