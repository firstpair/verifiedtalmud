import VerifiedTalmud.Catalog
/-! 47a:6, 47a:14, 47a:17. Use one kav of saffron as the reported remainder after Reish Lakish’s discussion with his daughter. For any total ending with that remainder the amount used falls strictly short of the whole. No total estate value is inferred. Distinguish unrestricted relinquishment from a release for intended collectors. These readings differ only for someone outside the intended class. This models the reply to the attempted proof about tithes. Record possible obligated and exempt components of a share. In Rabbi Yehuda HaNasi’s mixture both occur. Rabban Shimon ben Gamliel assigns separate shares. The later answer confines the proposed proof to Syria. -/
namespace Talmud.WhatRemainsAndWhatIsShared
open Catalog

def paragraph6 : List String := ["נפק", "ואתא", "יתיב", "קאכיל", "ושתי", "אמרה", "ליה", "ברתיה", "לא", "בעית", "מידי", "למזגא", "עליה", "אמר", "לה", "בתי", "כריסי", "כרי", "כי", "נח", "נפשיה", "שבק", "קבא", "דמוריקא", "קרא", "אנפשיה", "(תהלים", "מט,", "יא)", "ועזבו", "לאחרים", "חילם:"]
def paragraph14 : List String := ["לא", "לעולם", "דישראל", "וליקטינהו", "עובד", "כוכבים", "ודקא", "אמרת", "הא", "מפקרי", "וקיימי", "נהי", "דמפקרי", "אדעתא", "דישראל", "אדעתא", "דעובד", "כוכבים", "מי", "מפקרי"]
def paragraph17 : List String := ["תא", "שמע", "ישראל", "ועובד", "כוכבים", "שלקחו", "שדה", "בשותפות"]
def context47ap4 : List String := ["ריש", "לקיש", "זבין", "נפשיה", "ללודאי", "שקל", "בהדיה", "חייתא", "וגלגלתא", "אמר", "גמירי", "דיומא", "בתרא", "כל", "דבעי", "מינייהו", "עבדי", "ליה", "כי", "היכי", "דליחול", "אדמיה"]
def context47ap11 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתנן", "הלקט", "והשכחה", "והפאה", "של", "עובד", "כוכבים", "חייבין", "במעשר", "אלא", "א\"כ", "הפקיר"]
def context47bp1 : List String := ["טבל", "וחולין", "מעורבין", "זה", "בזה", "דברי", "רבי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "של", "עובד", "כוכבים", "פטור", "ושל", "ישראל", "חייב"]
def context47bp3 : List String := ["הכא", "נמי", "בסוריא", "וקסבר", "כיבוש", "יחיד", "לא", "שמיה", "כיבוש"]
def words : List String := paragraph6 ++ paragraph14 ++ paragraph17

def openTo (unrestricted intended : Bool) := unrestricted || intended
def allocated (resolved obligatedSide : Bool) := (obligatedSide || !resolved, !obligatedSide || !resolved)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context47ap4.drop 0).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbah-b-nachmani» then decide ((context47ap11.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabi» then decide ((context47bp1.drop 5).take 2 = ["דברי", "רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context47bp1.drop 7).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem saffron (used stock : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 3 = ["אמרה", "ליה", "ברתיה"] ∧
     (words.drop 16).take 2 = ["כריסי", "כרי"] ∧
     (words.drop 21).take 3 = ["שבק", "קבא", "דמוריקא"] ∧
     (words.drop 29).take 3 = ["ועזבו", "לאחרים", "חילם:"]) ∧
    (used + 1 = stock → used < stock ∧ stock - used = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem intendedCollectors (intended : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 43).take 9 = ["נהי", "דמפקרי", "אדעתא", "דישראל", "אדעתא", "דעובד", "כוכבים", "מי", "מפקרי"]) ∧
    (openTo true intended ≠ openTo false intended ↔ intended = false) := by
  refine ⟨by decide, ?_⟩
  cases intended <;> decide

theorem partnership (resolved side : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context47bp3.drop 0).take 3 = ["הכא", "נמי", "בסוריא"] ∧
     (words.drop 54).take 6 = ["ישראל", "ועובד", "כוכבים", "שלקחו", "שדה", "בשותפות"]) ∧
    ((allocated resolved side = (true,true) ↔ resolved = false) ∧ allocated true side = (side,!side)) := by
  refine ⟨by decide, ?_⟩
  cases resolved <;> cases side <;> decide

end Talmud.WhatRemainsAndWhatIsShared
