import VerifiedTalmud.Catalog
/-! 4:1:4. In the accounts of harvesting and stonework, model each assigned initial value by its later payment. With the combined amount fixed, verifying either of the two accounts settles the other by cancellation. For any positive shift from one account to the other there are equal combined totals with both individual valuations wrong. This illustrates the need to identify each payment with its own object. -/
namespace Talmud.ShmuelAndTheTwoTempleAdvances
open Catalog

def words : List String := ["כֵּיצַד", "הוּא", "עוֹשֶׂה.", "נוֹטֵל", "מָעוֹת", "מִן", "הָשּׁוּלְחָנִי", "וְנוֹתֵן", "לַקּוֹצְרִין", "וּלְשׁוֹמְרִין", "עַד", "שֶׁלֹּא", "יַקְרִב", "הָעוֹמֶר.", "מֵבִיא", "מָעוֹת", "מִתְּרוּמַת", "הִַלִּשְׁכָּה", "וּמְחַלְלָן", "עָלָיו.", "וְטָבוּ", "כֵן.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "בָּא.", "כָּל", "מַה", "שֶׁיִּתֵּן", "הֵן", "הֵן", "דָּמֶיהָ", "מִשָּׁעָה", "הָרִאשׁוֹנָה.", "תַּנֵּי.", "אַף", "בְּפַתָּחֵי", "אֲבָנִים", "כֵּן.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "נוֹטֵל", "מָעוֹת", "מִשּׁוּלְחָנִי", "וְנוֹתֵן", "לַחוֹצְבִין", "וּלְסַתָּתִין", "עַד", "שֶׁלֹּא", "תִינָּתֵן", "עַל", "גַּבֵּי", "הַדֹּימוֹס.", "[אַחַר", "כָּךְ]", "מֵבִיא", "מָעוֹת", "מִתְּרוּמַת", "הִַלִּשְׁכָּה", "וּמְחַלְלָן", "עָלֶיהָ.", "וְטָבָא", "הִיא", "כֵן.", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "שְׁמוּאֵל.", "כָּל", "מַה", "שֶׁיִּתֵּן", "הֵן", "הֵן", "דָּמָיו", "מִשָּׁעָה", "הָרִאשׁוֹנָה."]

def settled (initial final : Nat) := initial = final

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 71).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 66).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 7).take 3 = ["וְנוֹתֵן", "לַקּוֹצְרִין", "וּלְשׁוֹמְרִין"] ∧
     (words.drop 46).take 3 = ["וְנוֹתֵן", "לַחוֹצְבִין", "וּלְסַתָּתִין"] ∧
     (words.drop 72).take 8 = ["כָּל", "מַה", "שֶׁיִּתֵּן", "הֵן", "הֵן", "דָּמָיו", "מִשָּׁעָה", "הָרִאשׁוֹנָה."]) ∧
    (a+b = c+d → (settled a c ↔ settled b d)) := by
  refine ⟨by decide, ?_⟩
  unfold settled
  omega

theorem consequence (a b k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 27).take 8 = ["כָּל", "מַה", "שֶׁיִּתֵּן", "הֵן", "הֵן", "דָּמֶיהָ", "מִשָּׁעָה", "הָרִאשׁוֹנָה."] ∧
     (words.drop 35).take 5 = ["תַּנֵּי.", "אַף", "בְּפַתָּחֵי", "אֲבָנִים", "כֵּן."] ∧
     (words.drop 72).take 8 = ["כָּל", "מַה", "שֶׁיִּתֵּן", "הֵן", "הֵן", "דָּמָיו", "מִשָּׁעָה", "הָרִאשׁוֹנָה."]) ∧
    (0 < k → (a+k)+b = a+(b+k) ∧ ¬ settled (a+k) a ∧ ¬ settled b (b+k)) := by
  refine ⟨by decide, ?_⟩
  unfold settled; omega

end Talmud.ShmuelAndTheTwoTempleAdvances
