import VerifiedTalmud.Catalog
import VerifiedTalmud.SecondAward
/-! 8:5:1. In the categories described by this text, distinguish a present bar to collection from exemption. The flag denotes divorce or manumission where applicable. Fix the act and victim status at the time of injury. Compare the stated capital and own-slave exemptions with the separate rule for later payment. Use Nasa’s account where the first injury effects release. The second occurs after that change. The earlier award model then yields positive compensation exactly for a positive second valuation. -/
namespace Talmud.DeferredPaymentForInjury
open Catalog

def words : List String := ["משנה:", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "פְּגִיעָתָן", "רָעָה", "הַחוֹבֵל", "בָּהֶן", "חַיָיב", "וְהֵם", "שֶׁחָבְלוּ", "בַּאֲחֵרִים", "פְּטוּרִין.", "הָעֶבֶד", "וְהָאִשָּׁה", "פְּגִיעָתָן", "רָעָה", "הַחוֹבֵל", "בָּהֶן", "חַיָיב", "וְהֵם", "שֶׁחָבְלוּ", "בַּאֲחֵרִים", "פְּטוּרִין", "אֲבָל", "מְשַׁלְּמִין", "לְאַחַר", "זְמַן.", "נִתְגָּרְשָׁה", "הָאִשָּׁה", "וְנִשְׁתַּחְרֵר", "הָעֶבֶד", "חַיָיבִין", "לְשַׁלֵּם.", "הַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "וְעָשָׂה", "בָהֶם", "חַבּוּרָה", "וְהַחוֹבֵל", "בַּחֲבֵירוֹ", "בַּשַׁבָּת", "פָּטוּר", "מִכּוּלָּן", "מִפְּנֵי", "שֶׁהוּא", "נִידּוֹן", "בְּנַפְשׁוֹ.", "וְהַחוֹבֵל", "בְּעֶבֶד", "כְּנַעֲנִי", "שֶׁלּוֹ", "פָּטוּר", "מִכּוּלָּן."]
def context8s5p2 : List String := ["הלכה:", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "פְּגִיעָתָן", "רָעָה", "כול׳.", "תַּנֵּי.", "וְהָעֵדִים", "שֶׁאָמְרוּ", "מֵעִידִים", "אָנוּ", "עַל", "פְּלוֹנִי", "שֶׁסִּימָּא", "עֵין", "עַבְדּוֹ", "וְהִפִּיל", "שִׁינּוֹ", "שֶׁכֵּן", "הָרַב", "אוֹמֵר.", "וְנִמְצְאוּ", "זוֹמְמִין.", "מְשַׁלְּמִין", "לָעֶבֶד.", "וְכוּלֵּיהּ", "מִן", "אָהֵן", "עוֹבְדָא", "מֵימַר", "כֵּן.", "אָמַר", "רִבִּי", "נַסָּה.", "וִינּוּן", "דַּמְרוֹן", "כֵּן.", "מֵעִידִין", "אָנוּ", "עַל", "פְּלוֹנִי", "שֶׁנִּכְנַס", "תַּחַת", "יָדוֹ", "שָׁלֵם", "וְיָצָא", "חָבוּל", "בִּשְׁתַּיִם.", "יוֹצֵא", "לַחֵירוּת", "בָּרִאשׁוֹנָה", "וְנוֹתֵן", "לוֹ", "דְמֵי", "שְׁנִיָיה."]


inductive CaseType where
  | exempt | delayed | capital | ownSlave
  deriving DecidableEq
def due (t : CaseType) (released : Bool) :=
  match t with
  | .delayed => released
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rebbi-nasa» then decide ((context8s5p2.drop 32).take 3 = ["אָמַר", "רִבִּי", "נַסָּה."]) else
  false

theorem laterCollection (t : CaseType) :
    ((words.drop 9).take 4 = ["וְהֵם", "שֶׁחָבְלוּ", "בַּאֲחֵרִים", "פְּטוּרִין."] ∧
     (words.drop 24).take 4 = ["אֲבָל", "מְשַׁלְּמִין", "לְאַחַר", "זְמַן."] ∧
     (words.drop 28).take 6 = ["נִתְגָּרְשָׁה", "הָאִשָּׁה", "וְנִשְׁתַּחְרֵר", "הָעֶבֶד", "חַיָיבִין", "לְשַׁלֵּם."]) ∧
    (due t false = false ∧ (due t true ≠ due t false ↔ t = .delayed)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem independentGrounds (r : Bool) :
    ((words.drop 43).take 6 = ["פָּטוּר", "מִכּוּלָּן", "מִפְּנֵי", "שֶׁהוּא", "נִידּוֹן", "בְּנַפְשׁוֹ."] ∧
     (words.drop 49).take 6 = ["וְהַחוֹבֵל", "בְּעֶבֶד", "כְּנַעֲנִי", "שֶׁלּוֹ", "פָּטוּר", "מִכּוּלָּן."]) ∧
    ((due .capital r = due .delayed r ∧ due .ownSlave r = due .delayed r) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem secondInjury (a b x : Nat) :
    (inPassage «rebbi-nasa» = true ∧
     (context8s5p2.drop 49).take 7 = ["יוֹצֵא", "לַחֵירוּת", "בָּרִאשׁוֹנָה", "וְנוֹתֵן", "לוֹ", "דְמֵי", "שְׁנִיָיה."] ∧
     (words.drop 49).take 6 = ["וְהַחוֹבֵל", "בְּעֶבֶד", "כְּנַעֲנִי", "שֶׁלּוֹ", "פָּטוּר", "מִכּוּלָּן."]) ∧
    (SecondAward.award «rebbi-nasa» a b x → (0 < x ↔ 0 < b)) := by
  refine ⟨by decide, ?_⟩
  simp [SecondAward.award]
  intro h
  omega

end Talmud.DeferredPaymentForInjury
