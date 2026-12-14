import VerifiedTalmud.Catalog
/-! 15b:12–13. The flags mark a gentile buyer and a Jew suspected of selling to gentiles. Rav Naḥman, citing Rabba bar Avuh, forbids both; the story says Rabba then ran after the buyer of his donkey. The flags mark a gentile and a Jewish armed bandit. Rav Dimi bar Abba extends the prohibition to the bandit; he is not linked because the catalog has no entry for him. -/
namespace Talmud.SuspectedJewAndArmedBandit
open Catalog

def paragraph12 : List String := ["וכי", "תימא", "כותי", "לא", "עביד", "תשובה", "ישראל", "עביד", "תשובה", "והאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "כדרך", "שאמרו", "אסור", "למכור", "לעובד", "כוכבים", "כך", "אסור", "למכור", "לישראל", "החשוד", "למכור", "לעובד", "כוכבים", "רהיט", "בתריה", "תלתא", "פרסי", "וא\"ד", "פרסא", "בחלא", "ולא", "אדרכיה"]
def paragraph13 : List String := ["א\"ר", "דימי", "בר", "אבא", "כדרך", "שאסור", "למכור", "לעובד", "כוכבים", "אסור", "למכור", "ללסטים", "ישראל", "ה\"ד", "אי", "דחשיד", "דקטיל", "פשיטא", "היינו", "עובד", "כוכבים"]

def words : List String := paragraph12 ++ paragraph13
abbrev maySell (buyerGentile suspected : Bool) := !buyerGentile && !suspected
abbrev maySellArms (gentile bandit : Bool) := !gentile && !bandit

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 13).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 22).take 8 = ["כך", "אסור", "למכור", "לישראל", "החשוד", "למכור", "לעובד", "כוכבים"]) ∧
    (maySell false false = true ∧ maySell false true = false ∧ maySell true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 43).take 9 = ["כדרך", "שאסור", "למכור", "לעובד", "כוכבים", "אסור", "למכור", "ללסטים", "ישראל"]) ∧
    (maySellArms false true = false ∧ maySellArms g false = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SuspectedJewAndArmedBandit
