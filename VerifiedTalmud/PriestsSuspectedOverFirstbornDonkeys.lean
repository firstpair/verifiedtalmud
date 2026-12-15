import VerifiedTalmud.Catalog
/-! 12b:14–15. The flags mark that the priest asks for it and that it is redeemed in the owner’s presence. It may be handed over only when redeemed before him, whatever the priest says. The flags mark that the priest is known to use unredeemed donkeys and that he rules permissively for himself. Either is enough for suspicion; the baraita teaches the second. Plain Rav Naḥman is taken to be Rav Naḥman bar Ya’akov. -/
namespace Talmud.PriestsSuspectedOverFirstbornDonkeys
open Catalog

def paragraph14 : List String := ["נתנו", "לכהן", "כו':", "תנינא", "להא", "דת\"ר", "ישראל", "שהיה", "לו", "פטר", "חמור", "בתוך", "ביתו", "ואמר", "לו", "הכהן", "תנהו", "לי", "ואני", "אפדהו", "הרי", "זה", "לא", "יתנו", "לו", "אא\"כ", "פדאו", "בפניו"]
def paragraph15 : List String := ["א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "זאת", "אומרת", "נחשדו", "הכהנים", "על", "פטרי", "חמורים", "פשיטא", "מהו", "דתימא", "ה\"מ", "היכא", "דמחזק", "לן", "דמיקרי", "אבל", "בסתמא", "לא", "קמ\"ל", "דמורה", "בה", "היתירא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayHandOver (priestAsks redeemedInFront : Bool) : Bool := redeemedInFront && (priestAsks || redeemedInFront)
abbrev priestsSuspect (knownToUse rulesPermissively : Bool) : Bool := knownToUse || rulesPermissively

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 31).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 22).take 6 = ["לא", "יתנו", "לו", "אא\"כ", "פדאו", "בפניו"]) ∧
    (mayHandOver a r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (k r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 36).take 5 = ["נחשדו", "הכהנים", "על", "פטרי", "חמורים"]) ∧
    (priestsSuspect k r = true ↔ k = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

end Talmud.PriestsSuspectedOverFirstbornDonkeys
