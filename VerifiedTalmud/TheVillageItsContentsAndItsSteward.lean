import VerifiedTalmud.Catalog
/-! 4:7:1. Separate listed fixed assets from movable contents. Reserve the steward for the named opinion. Use the aligned rendering of the final term as steward. Apply his inclusion even in the bare village sale. -/
namespace Talmud.TheVillageItsContentsAndItsSteward
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "אֶת", "הָעִיר", "מָכַר", "בָּתִּים", "בּוֹרוֹת", "שִׁיחִין", "וּמְעָרוֹת", "מֶרְחֲצָאוֹת", "וְשׁוֹבְכוֹת", "בֵּית", "הַבַּדִּין", "וּבֵית", "הַשְׁלָחִין", "אֲבָל", "לֹא", "אֶת", "הַמִּטַּלְטְלִין.", "וּבִזְמַן", "שֶׁאָמַר", "לוֹ", "הִיא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ", "אֲפִילוּ", "הָיוּ", "בָהּ", "בְּהֵמָה", "וַעֲבָדִים", "הֲרֵי", "כוּלָּן", "מְכוּרִין.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "הַמּוֹכֵר", "אֶת", "הָעִיר", "מָכַר", "אֶת", "הַסַּנְטָר."]

abbrev passes (fixed inclusive steward : Bool) := fixed || inclusive || steward

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 34).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 4 = ["אֲבָל", "לֹא", "אֶת", "הַמִּטַּלְטְלִין."] ∧
     (words.drop 22).take 4 = ["הִיא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ"] ∧
     (words.drop 31).take 3 = ["הֲרֵי", "כוּלָּן", "מְכוּרִין."]) ∧
    ((passes f true false ≠ passes f false false) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 11 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "הַמּוֹכֵר", "אֶת", "הָעִיר", "מָכַר", "אֶת", "הַסַּנְטָר."]) ∧
    (passes false i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheVillageItsContentsAndItsSteward
