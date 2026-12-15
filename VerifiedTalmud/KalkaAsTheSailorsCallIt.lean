import VerifiedTalmud.Catalog
/-! 9:1:8. The flags mark wool and linen in the fabric. The mishna lists silk and kalakh, neither wool nor linen, among fabrics free of the prohibition, so no mixture arises. The first flag marks that he asked all the seafarers, the second that they agreed on the name. Having asked them all, he took their answer, kalka, as the name. In this baraita he is taken as Rabban Shimon ben Gamliel of Usha, the father of Rabbi Yehuda HaNasi. -/
namespace Talmud.KalkaAsTheSailorsCallIt
open Catalog

def words : List String := ["הַשֵּׂירָיִין", "וְהַכַּלָּךְ.", "הַשֵּׂירָיִין", "מֵטַכְּסָה.", "וְהַכַּלָּךְ", "אַגְבִּין", "קֵיסָרָיֵי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "חִיזַּרְתִּי", "עַל", "כָּל", "מַפְרִשֵׂי", "הַיָּם", "וְאָמְרוּ", "כַּלְכָּה", "שְׁמוֹ."]

abbrev mixedKinds (wool linen : Bool) : Bool := wool && linen
abbrev identified (askedAll sailorsAgree : Bool) : Bool := askedAll && sailorsAgree

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 2 = ["הַשֵּׂירָיִין", "וְהַכַּלָּךְ."]) ∧
    (mixedKinds false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 3 = ["וְאָמְרוּ", "כַּלְכָּה", "שְׁמוֹ."]) ∧
    (identified true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KalkaAsTheSailorsCallIt
