import VerifiedTalmud.Catalog
/-! 9:12:1. He returns the pillow by night and the plough by day, but not to the heirs if the debtor died. The flag is Rabban Shimon ben Gamliel’s view; days count from the taking. Even to the debtor himself he returns it only for thirty days; after that the court sells it. Rabban Shimon ben Gamliel of the Mishna is taken to be Rabban Shimon ben Gamliel II. -/
namespace Talmud.PledgeReturnedForThirtyDays
open Catalog

def words : List String := ["משנה:", "הַמַּלְוֶה", "אֶת", "חֲבֵירוֹ", "לֹא", "יְמַשְׁכְּנֶנּוּ", "אֶלָּא", "בְּבֵית", "דִּין", "וְלֹא", "יִכָּנֵס", "לְבֵיתוֹ", "לִיטּוֹל", "מַּשְׁכּוֹנוֹ", "שֶׁנֶּאֲמַר", "בַּחוּץ", "תַּעֲמוֹד.", "הָיוּ", "לוֹ", "שְׁנֵי", "כֵלִים", "נוֹטֵל", "אֶחָד", "וּמַחֲזִיר", "אֶחָד.", "מַחֲזִיר", "אֶת", "הַכַּר", "בַּלַּיְלָה", "וְאֶת", "הַמַּחֲרֵישָׁה", "בַיּוֹם.", "וְאִם", "מֵת", "אֵינוֹ", "מַחֲזִיר", "לְיוֹרְשָׁיו.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אַף", "לְעַצְמוֹ", "אֵינֶנּוּ", "מַחֲזִיר", "אֶלָּא", "עַד", "שְׁלֹשִׁים", "יוֹם", "וּמִשְׁלֹשִׁים", "יוֹם", "וּלְהַלָּן", "מוֹכְרָן", "בְּבֵית", "דִּין."]

abbrev mustReturn (dead : Bool) (day : Nat) (rsgView : Bool) : Bool := !dead && (!rsgView || day ≤ 30)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 37).take 5 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 4 = ["וְאִם", "מֵת", "אֵינוֹ", "מַחֲזִיר"]) ∧
    (mustReturn true 10 r = false ∧ mustReturn false 10 r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 37).take 13 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אַף", "לְעַצְמוֹ", "אֵינֶנּוּ", "מַחֲזִיר", "אֶלָּא", "עַד", "שְׁלֹשִׁים", "יוֹם"]) ∧
    (mustReturn false 31 true = false ∧ mustReturn false 30 r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PledgeReturnedForThirtyDays
