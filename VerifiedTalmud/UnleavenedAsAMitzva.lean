import VerifiedTalmud.Catalog
/-! 1:1:4. The flags mark that the flour was dedicated and that it is eaten unleavened. Before dedication one may eat it leavened or unleavened. After dedication only unleavened eating fulfils the commandment, as with the levirate wife after the brother’s marriage. Rebbi Huna is the Jerusalem Talmud’s רבי הונא, catalogued as rebbi-huna. -/
namespace Talmud.UnleavenedAsAMitzva
open Catalog

def words : List String := ["רִבִּי", "הוּנָא", "פָּתַר", "מַתְנִיתָא.", "מַצּוֹת", "תֵּאָכֵל.", "מִצְוָה.", "לְפִי", "שֶׁהָיְתָה", "בִּכְלַל", "הֵיתֵירָה", "עַד", "שֶׁלֹּא", "הִקְדִּישָׁהּ.", "רוֹצֶה", "לוֹכַל", "חָמֵץ", "אוֹכֵל.", "מַצָּה", "אוֹכֵל.", "תַּלְמוּד", "לוֹמַר", "מַצּוֹת", "יֵאָכֵל.", "מִצְוָה.", "כְּיוֹצֵא", "בוֹ", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "מִצְוָה.", "לְפִי", "שֶׁהָיְתָה", "בִּכְלַל", "הֵיתֵר", "עַד", "שֶׁלֹּא", "נִישֵּׂאת", "לְאָחִיו.", "רָצָה", "לִכְנוֹס", "לְשֵׁם", "תּוֹאָר", "כּוֹנֵס.", "לְשֵׁם", "מָמוֹן", "כּוֹנֵס.", "נִישֵּׂאת", "לְאָחִיו", "וְנֶאֶסְרָה.", "מֵת", "אָחִיו", "בְּלֹא", "בָנִים", "חָזְרָה", "וְהוּתְּרָה.", "יָכוֹל", "תַּחֲזוֹר", "לְהֵיתֵירָהּ", "הָרִאשׁוֹן.", "רָצָה", "לִכְנוֹס", "לְשֵׁם", "תּוֹאָר", "כּוֹנֵס.", "לְשֵׁם", "מָמוֹן", "כּוֹנֵס.", "תַּלְמוּד", "לוֹמַר", "יְבָמָהּ", "יָבוֹא", "עָלֶיהָ.", "מִצְוָה."]

abbrev obligatory (afterDedication unleavened : Bool) : Bool := !afterDedication || unleavened

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 0).take 3 = ["רִבִּי", "הוּנָא", "פָּתַר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 14).take 3 = ["רוֹצֶה", "לוֹכַל", "חָמֵץ"]) ∧
    (obligatory false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 20).take 3 = ["תַּלְמוּד", "לוֹמַר", "מַצּוֹת"]) ∧
    (obligatory true false = false ∧ obligatory a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UnleavenedAsAMitzva
