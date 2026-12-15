import VerifiedTalmud.Catalog
/-! 5:4:3. The first flag marks his view, the second that the rabbis’ opening leaves little of the cover. It is a stringency, since the rabbis’ opening leaves little. The Rabban Simeon ben Gamliel of this Mishnah is taken to be the second of that name. The flags are as before. The rabbis’ view is not the stricter one. -/
namespace Talmud.RabbansViewIsAStringency
open Catalog

def words : List String := ["אַתְּ", "סְבַר", "דְּהָדָא", "דְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "לְקוּלָּא", "וְלֵית", "הִיא", "אֶלָּא", "לְחוּמְרָא.", "דְּשִׁיתוֹמְהוֹן", "דְּרַבָּנִן", "מְעַט", "מַגָּף."]

abbrev stricterThanRabbis (rsgView rabbisLeaveLittle : Bool) : Bool := rsgView && rabbisLeaveLittle

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 3).take 4 = ["דְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 4 = ["לְקוּלָּא", "וְלֵית", "הִיא", "אֶלָּא"]) ∧
    (stricterThanRabbis true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 3 = ["דְּשִׁיתוֹמְהוֹן", "דְּרַבָּנִן", "מְעַט"]) ∧
    (stricterThanRabbis false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RabbansViewIsAStringency
