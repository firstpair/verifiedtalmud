import VerifiedTalmud.Catalog
/-! 1:8:3. The first flag marks flight from the Land abroad, the second flight from abroad into the Land. One who fled abroad is executed at once. Rabban Shimon ben Gamliel of this baraita is taken to be the second of that name. The flags are as before. He is not executed at once; he is tried anew. -/
namespace Talmud.FledToOrFromTheLand
open Catalog

def words : List String := ["תַּנֵּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "מְחוּיְיבֵי", "מִיתוֹת", "שֶׁבָּרְחוּ", "מִן", "הָאָרֶץ", "לְחוּצָה", "לָאָרֶץ", "מֵמִיתִין", "אוֹתָן", "מִיָּד.", "בָּרְחוּ", "מֵחוּצָה", "לָאָרֶץ", "לָאָרֶץ", "אֵין", "מֵמִיתִין", "אוֹתָן", "מִיָּד", "אֶלָּא", "דָנִין", "אוֹתָן", "כַּתְּחִילָּה."]

abbrev executeAtOnce (fledAbroad fledIntoLand : Bool) : Bool := fledAbroad && !fledIntoLand

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 9 = ["מְחוּיְיבֵי", "מִיתוֹת", "שֶׁבָּרְחוּ", "מִן", "הָאָרֶץ", "לְחוּצָה", "לָאָרֶץ", "מֵמִיתִין", "אוֹתָן"]) ∧
    (executeAtOnce true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 7 = ["בָּרְחוּ", "מֵחוּצָה", "לָאָרֶץ", "לָאָרֶץ", "אֵין", "מֵמִיתִין", "אוֹתָן"]) ∧
    (executeAtOnce a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FledToOrFromTheLand
