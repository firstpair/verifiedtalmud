import VerifiedTalmud.Catalog
/-! 3:4:1. The flags mark that the produce is spoiling and that it is sold. The first Tanna: even if it is spoiling, he does not touch it. The flags mark spoiling produce and a sale before the court. He sells it before the court, as returning lost property. In the Mishnah he is rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.RabbanShimonSellsTheDeposit
open Catalog

def words : List String := ["משנה:", "הַמַּפְקִיד", "פֵּירוֹת", "אֵצֶל", "חֲבֵירוֹ", "אֲפִילוּ", "הֶן", "אוֹבְדִין", "לֹא", "יִגַּע", "בָּהֶן.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "מוֹכְרָן", "בִּפְנֵי", "בֵית", "דִּין", "מִפְּנֵי", "הָשֵׁב", "אֲבֵידָה", "לַבְּעָלִין."]

abbrev firstTannaAllows (spoiling sold : Bool) : Bool := !sold && !spoiling
abbrev rsgAllows (spoiling beforeCourt : Bool) : Bool := spoiling && beforeCourt

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 5 = ["אֲפִילוּ", "הֶן", "אוֹבְדִין", "לֹא", "יִגַּע"]) ∧
    (firstTannaAllows s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 4 = ["מוֹכְרָן", "בִּפְנֵי", "בֵית", "דִּין"]) ∧
    (rsgAllows true true = true ∧ rsgAllows s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbanShimonSellsTheDeposit
