import VerifiedTalmud.Catalog
/-! 2:4:5–6. The first flag marks a Torah that is only written, the second the admonitions. He reads “most of My teaching” as the admonitions; still, the written teaching is “considered foreign”. The first flag marks an oral Torah, the second written books. Both Israel and the nations bring out books; only the oral teaching distinguishes Israel. Jerusalem Rebbi Avin is entered as rabbi-avin-(ravin). -/
namespace Talmud.MostOfMyTeachingWritten
open Catalog

def paragraph5 : List String := ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "אוֹמֵר", "אֶכְתָּוב", "לוֹ", "רוּבֵּי", "תּוֹרָתִי", "אֵילּוּ", "הַתּוֹכָחוֹת.", "אֲפִילוּ", "כֵן", "[לֹא", "כְּמוֹ]", "זָר", "נֶחְשָׁבוּ."]
def paragraph6 : List String := ["אָמַר", "רִבִּי", "אָבִין", "אִילוּלֵי", "כָתַבְתִּי", "לְךָ", "רוּבֵּי", "תוֹרָתִי", "לֹא", "כְּמוֹ", "זָר", "נֶחְשָׁבוּ.", "מַה", "בֵּינָן", "לָאוּמּוֹת.", "אֵילּוּ", "מוֹצִיאִין", "סִפְרֵיהֶן", "וְאֵילּוּ", "מוֹצִיאִין", "סִפְרֵיהֶן.", "אֵילּוּ", "מוֹצִיאִין", "דִּפְתֶּרֵיהֶן", "וְאֵילּוּ", "מוֹצִיאִין", "דִּפְתֶּרֵיהֶן."]

def words : List String := paragraph5 ++ paragraph6
abbrev consideredForeign (onlyWritten _admonitions : Bool) : Bool := onlyWritten
abbrev distinct (oralTorah _books : Bool) : Bool := oralTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 17).take 3 = ["אָמַר", "רִבִּי", "אָבִין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 5).take 5 = ["אֶכְתָּוב", "לוֹ", "רוּבֵּי", "תּוֹרָתִי", "אֵילּוּ"]) ∧
    (consideredForeign true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 32).take 5 = ["אֵילּוּ", "מוֹצִיאִין", "סִפְרֵיהֶן", "וְאֵילּוּ", "מוֹצִיאִין"]) ∧
    (distinct false b = false ∧ distinct true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MostOfMyTeachingWritten
