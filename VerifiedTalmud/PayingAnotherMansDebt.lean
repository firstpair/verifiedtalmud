import VerifiedTalmud.Catalog
/-! 13:2:2. The flags record that the debtor could have negotiated a reduction and that the payment was support for a wife. No one expects a man to let his wife starve. He could have negotiated with the creditor and had part forgiven, unless the payment was for his wife’s support. -/
namespace Talmud.PayingAnotherMansDebt
open Catalog

def words : List String := ["הלכה:", "מִי", "שֶׁהָלַךְ", "לוֹ", "לִמְדִינַת", "הַיָּם", "כול׳.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי.", "הַפּוֹרֵעַ", "שְׁטַר", "חוֹבוֹ", "לַחֲבֵירוֹ", "שֶׁלֹּא", "מִדַּעְתּוֹ.", "תַּפְלוּגְתָא", "דְּחָנָן", "וּבְנֵי", "כֹהֲנִים", "גְּדוֹלִים.", "אָמַר", "רִבִּי", "יוֹסֵי.", "טַעֲמוֹן", "דִבְנֵי", "כֹהֲנִים", "גְּדוֹלִים.", "תַּמָּן", "לֹא", "עָלְתָה", "עַל", "דַּעְתּוֹ", "שֶׁתָּמוּת", "אִשְׁתּוֹ", "בְּרָעָב.", "בְּרַם", "הָכָא", "מְפַיֵיס", "הֲוֵינָא", "לֵיהּ", "הוּא", "מְחֵיל", "לִי.", "הַגַּע", "בְּעַצְמָךְ", "דַהֲוָה", "גַבֵּיהּ", "מַשְׁכּוֹן.", "מְפַיֵיס", "הֲוֵינָא", "לֵיהּ", "וְהוּא", "יְהַב", "לִי", "מַשְׁכּוֹנִי.", "עַד", "כְּדוֹן", "בְּבַעַל", "חוֹב", "שֶׁאֵינוֹ", "דוֹחֵק.", "וַאֲפִילוּ", "בְּבַעַל", "חוֹב", "שֶׁהוּא", "דוֹחֵק.", "שְׁמָעִינָן", "מִן", "הָדָא.", "וְשׁוֹקֵל", "אֶת", "שִׁקלוֹ.", "וְלֹא", "שָׁקַל", "אֵין", "ממַשְׁכְּנִין", "אוֹתוֹ.", "הָדָא", "אָמְרָה.", "וַאֲפִילוּ", "בְּבַעַל", "חוֹב", "שֶׁהוּא", "דוֹחֵק.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "דְּתַנִּינָן.", "וּמַקְרִיב", "עָלָיו", "קִינֵּי", "זָבִין", "וְקִינֵּי", "זָבוֹת", "קִינֵּי", "יוֹלְדוֹת", "חַטָּאוֹת", "וַאֲשָׁמוֹת.", "לֹא", "בְּשֶׁלֹּא̇", "נָתַן", "לְתוֹךְ", "יָדוֹ", "כְּלוּם.", "[וָכָא", "בְּשֶׁלֹּא", "יַכְנִס", "לְתוֹךְ", "יָדָיו", "כְּלוּם.]"]

abbrev mustRepay (debtorCouldNegotiate wifeSupport : Bool) := wifeSupport || !debtorCouldNegotiate

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 7).take 5 = ["רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 30).take 8 = ["תַּמָּן", "לֹא", "עָלְתָה", "עַל", "דַּעְתּוֹ", "שֶׁתָּמוּת", "אִשְׁתּוֹ", "בְּרָעָב."]) ∧
    (mustRepay n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n w : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 40).take 6 = ["מְפַיֵיס", "הֲוֵינָא", "לֵיהּ", "הוּא", "מְחֵיל", "לִי."]) ∧
    (mustRepay n w = false ↔ n = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.PayingAnotherMansDebt
